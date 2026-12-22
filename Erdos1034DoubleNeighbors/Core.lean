module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Erdos1034DoubleNeighbors.Core
/-!
  Упорядоченные рёбра и треугольники.
  Нормированные счётчики принимают значения в ℝ.
-/

section Basic

variable {V : Type*} [Fintype V]

def order (V : Type*) [Fintype V] : ℝ :=
  Fintype.card V

def pick (P : V → Prop) : Finset V :=
  Finset.univ.filter P

theorem mem_pick (P : V → Prop) (v : V) :
    v ∈ pick P ↔ P v := by
  simp [pick]

def mass (P : V → Prop) : ℝ :=
  ∑ v : V, if P v then (order V)⁻¹ else 0

theorem order_nonneg (V : Type*) [Fintype V] :
    0 ≤ order V := by
  unfold order
  positivity

theorem order_pos (V : Type*) [Fintype V] [Nonempty V] :
    0 < order V := by
  unfold order
  exact_mod_cast Fintype.card_pos

theorem mass_card (P : V → Prop) :
    mass P = ((pick P).card : ℝ) / order V := by
  unfold mass pick
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

theorem mass_nonneg (P : V → Prop) :
    0 ≤ mass P := by
  rw [mass_card]
  exact div_nonneg (by positivity) (order_nonneg V)

theorem mass_mono {P Q : V → Prop}
    (h : ∀ v, P v → Q v) :
    mass P ≤ mass Q := by
  rw [mass_card, mass_card]
  apply div_le_div_of_nonneg_right _ (order_nonneg V)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro v hv
  exact (mem_pick Q v).mpr (h v ((mem_pick P v).mp hv))

theorem mass_positive [Nonempty V] {P : V → Prop}
    {v : V} (h : P v) :
    0 < mass P := by
  rw [mass_card]
  apply div_pos _ (order_pos V)
  have hp : 0 < (pick P).card :=
    Finset.card_pos.mpr ⟨v, (mem_pick P v).mpr h⟩
  exact_mod_cast hp

theorem mass_univ [Nonempty V] :
    mass (fun _ : V => True) = 1 := by
  rw [mass_card]
  have hn := (order_pos V).ne'
  have he : pick (fun _ : V => True) = Finset.univ := by
    ext x
    simp [pick]
  rw [he, Finset.card_univ]
  change order V / order V = 1
  exact div_self hn

theorem mass_singleton (x : V) :
    mass (fun v => v = x) = (order V)⁻¹ := by
  rw [mass_card]
  have he : pick (fun v => v = x) = ({x} : Finset V) := by
    ext v
    simp [pick]
  rw [he, Finset.card_singleton, Nat.cast_one, one_div]

theorem sum_scale [Nonempty V] (P : V → Prop)
    [DecidablePred P] (r : ℝ) :
    (∑ v : V, if P v then r else 0) =
      order V * (mass P * r) := by
  unfold mass
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : P v
  · simp only [if_pos h, ← mul_assoc,
      mul_inv_cancel₀ (order_pos V).ne', one_mul]
  · simp [h]

variable (G : SimpleGraph V)

def JoinedToTwo (T Y : Finset V) : Prop :=
  ∀ v ∈ Y, ∃ x ∈ T, ∃ y ∈ T,
    x ≠ y ∧ G.Adj v x ∧ G.Adj v y

def FullY (T : Finset V) : Finset V :=
  pick fun v => ∃ x ∈ T, ∃ y ∈ T,
    x ≠ y ∧ G.Adj v x ∧ G.Adj v y

theorem joined_iff_subset (T Y : Finset V) :
    JoinedToTwo G T Y ↔ Y ⊆ FullY G T := by
  constructor
  · intro h v hv
    exact (mem_pick _ v).mpr (h v hv)
  · intro h v hv
    exact (mem_pick _ v).mp (h hv)

omit [Fintype V] in
theorem empty_joined (T : Finset V) :
    JoinedToTwo G T ∅ := by
  intro v hv
  simp at hv

def Both (x y v : V) : Prop :=
  G.Adj x v ∧ G.Adj y v

def Neither (x y v : V) : Prop :=
  ¬ G.Adj x v ∧ ¬ G.Adj y v

def Tri (x y z : V) : Prop :=
  G.Adj x y ∧ G.Adj x z ∧ G.Adj y z

def Hit (x y z v : V) : Prop :=
  (G.Adj x v ∧ G.Adj y v) ∨
  (G.Adj y v ∧ G.Adj z v) ∨
  (G.Adj z v ∧ G.Adj x v)

def AllThree (x y z v : V) : Prop :=
  G.Adj x v ∧ G.Adj y v ∧ G.Adj z v

def NoneThree (x y z v : V) : Prop :=
  ¬ G.Adj x v ∧ ¬ G.Adj y v ∧ ¬ G.Adj z v

def Quad (x y z w : V) : Prop :=
  Tri G x y z ∧ AllThree G x y z w

def deg (x : V) : ℝ :=
  mass (fun v => G.Adj x v)

def book (x y : V) : ℝ :=
  mass (Both G x y)

def miss (x y : V) : ℝ :=
  mass (Neither G x y)

def yval (x y z : V) : ℝ :=
  mass (Hit G x y z)

def tval (x y z : V) : ℝ :=
  mass (AllThree G x y z)

def zval (x y z : V) : ℝ :=
  mass (NoneThree G x y z)

def dsum (x y z : V) : ℝ :=
  deg G x + deg G y + deg G z

omit [Fintype V] in
theorem tri_rot {x y z : V} (h : Tri G x y z) :
    Tri G y z x :=
  ⟨h.2.2, h.1.symm, h.2.1.symm⟩

omit [Fintype V] in
theorem tri_rot_iff (x y z : V) :
    Tri G x y z ↔ Tri G y z x := by
  exact ⟨tri_rot G, fun h => tri_rot G (tri_rot G h)⟩

omit [Fintype V] in
theorem quad_rot {x y z w : V} (h : Quad G x y z w) :
    Quad G y z w x :=
  ⟨⟨h.1.2.2, h.2.2.1, h.2.2.2⟩,
   h.1.1.symm, h.1.2.1.symm, h.2.1.symm⟩

omit [Fintype V] in
theorem quad_rot_iff (x y z w : V) :
    Quad G x y z w ↔ Quad G y z w x := by
  exact ⟨quad_rot G,
    fun h => quad_rot G (quad_rot G (quad_rot G h))⟩

theorem y_rot (x y z : V) :
    yval G x y z = yval G y z x := by
  unfold yval
  congr 1
  funext v
  apply propext
  unfold Hit
  tauto

theorem t_rot (x y z : V) :
    tval G x y z = tval G y z x := by
  unfold tval
  congr 1
  funext v
  apply propext
  unfold AllThree
  tauto

theorem book_nonneg (x y : V) :
    0 ≤ book G x y :=
  mass_nonneg _

theorem miss_nonneg (x y : V) :
    0 ≤ miss G x y :=
  mass_nonneg _

theorem t_nonneg (x y z : V) :
    0 ≤ tval G x y z :=
  mass_nonneg _

theorem z_nonneg (x y z : V) :
    0 ≤ zval G x y z :=
  mass_nonneg _

theorem t_le_y (x y z : V) :
    tval G x y z ≤ yval G x y z := by
  apply mass_mono
  intro v h
  exact Or.inl ⟨h.1, h.2.1⟩

theorem book_le_y (x y z : V) :
    book G x y ≤ yval G x y z := by
  apply mass_mono
  intro v h
  exact Or.inl h

theorem book_le_deg_right (x y : V) :
    book G x y ≤ deg G y := by
  apply mass_mono
  intro v h
  exact h.2

theorem book_pos [Nonempty V] {x y z : V}
    (h : Tri G x y z) :
    0 < book G x y :=
  mass_positive (v := z) (P := Both G x y) ⟨h.2.1, h.2.2⟩

theorem deg_pos [Nonempty V] {x y : V}
    (h : G.Adj x y) :
    0 < deg G x :=
  mass_positive (v := y) (P := fun v => G.Adj x v) h

/-! Поточечное включение-исключение для пары вершин. -/

theorem pair_identity [Nonempty V] (x y : V) :
    book G x y - miss G x y =
      deg G x + deg G y - 1 := by
  have h :
      book G x y + mass (fun _ : V => True) =
        deg G x + deg G y + miss G x y := by
    unfold book miss deg mass
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hx : G.Adj x v <;>
      by_cases hy : G.Adj y v <;>
      simp [Both, Neither, hx, hy]
  rw [mass_univ] at h
  linarith

/-! Три тождества по восьми маскам соседства. -/

theorem triangle_identities [Nonempty V] (x y z : V) :
    yval G x y z + 2 * tval G x y z =
      book G x y + book G y z + book G z x ∧
    yval G x y z + 1 + tval G x y z =
      dsum G x y z + zval G x y z ∧
    miss G x y + miss G y z + miss G z x =
      1 - yval G x y z + 2 * zval G x y z := by
  have h₁ :
      yval G x y z + 2 * tval G x y z =
        book G x y + book G y z + book G z x := by
    unfold yval tval book mass
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hx : G.Adj x v <;>
      by_cases hy : G.Adj y v <;>
      by_cases hz : G.Adj z v <;>
      simp [Hit, AllThree, Both, hx, hy, hz] <;> ring
  have h₂ :
      yval G x y z + mass (fun _ : V => True) + tval G x y z =
        dsum G x y z + zval G x y z := by
    unfold yval tval dsum deg zval mass
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hx : G.Adj x v <;>
      by_cases hy : G.Adj y v <;>
      by_cases hz : G.Adj z v <;>
      simp [Hit, AllThree, NoneThree, hx, hy, hz]
  have h₃ :
      miss G x y + miss G y z + miss G z x + yval G x y z =
        mass (fun _ : V => True) + 2 * zval G x y z := by
    unfold miss yval zval mass
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hx : G.Adj x v <;>
      by_cases hy : G.Adj y v <;>
      by_cases hz : G.Adj z v <;>
      simp [Hit, Neither, NoneThree, hx, hy, hz] <;> ring
  rw [mass_univ] at h₂ h₃
  exact ⟨h₁, h₂, by linarith⟩

theorem opposite_degree (x y z : V) :
    deg G z ≤ miss G x y + yval G x y z := by
  unfold deg miss yval mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  have hn : 0 ≤ (order V)⁻¹ :=
    inv_nonneg.mpr (order_nonneg V)
  generalize (order V)⁻¹ = a at hn ⊢
  by_cases hx : G.Adj x v <;>
    by_cases hy : G.Adj y v <;>
    by_cases hz : G.Adj z v <;>
    simp [Hit, Neither, hx, hy, hz, hn]

/-!
  У концов ребра имеется дополнительный вклад 2/n.
  Здесь существенно отсутствие петель.
-/

theorem book_plus_two {x y z : V}
    (h : Tri G x y z) :
    book G x y + 2 / order V ≤ yval G x y z := by
  have hxy := h.1
  have hxz := h.2.1
  have hyz := h.2.2
  have hne := hxy.ne
  have hn : 0 ≤ (order V)⁻¹ :=
    inv_nonneg.mpr (order_nonneg V)
  have hh :
      book G x y + mass (fun v => v = x) +
        mass (fun v => v = y) ≤ yval G x y z := by
    unfold book yval mass
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    by_cases hvx : v = x
    · subst v
      simp [Both, Hit, hxy.symm, hxz.symm, hne]
    by_cases hvy : v = y
    · subst v
      simp [Both, Hit, hxy, hyz.symm, hne.symm]
    · simp only [if_neg hvx, if_neg hvy, add_zero]
      by_cases hb : Both G x y v
      · have ht : Hit G x y z v := Or.inl hb
        simp only [if_pos hb, if_pos ht, le_refl]
      · rw [if_neg hb]
        by_cases ht : Hit G x y z v
        · rw [if_pos ht]
          exact hn
        · simp only [if_neg ht, le_refl]
  rw [mass_singleton, mass_singleton] at hh
  rw [div_eq_mul_inv]
  linarith

/-! Переход к сигнатуре JoinedToTwo и IsNClique. -/

omit [Fintype V] in
theorem triangle_clique [DecidableEq V] {x y z : V}
    (h : Tri G x y z) :
    G.IsNClique 3 ({x, y, z} : Finset V) := by
  have hxy := h.1
  have hxz := h.2.1
  have hyz := h.2.2
  have hyx := hxy.symm
  have hzx := hxz.symm
  have hzy := hyz.symm
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    change u ∈ ({x, y, z} : Finset V) at hu
    change v ∈ ({x, y, z} : Finset V) at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl <;>
      first | contradiction | assumption
  · simp [hxy.ne, hxz.ne, hyz.ne]

theorem hit_joined [DecidableEq V] {x y z : V}
    (h : Tri G x y z) :
    JoinedToTwo G {x, y, z} (pick (Hit G x y z)) := by
  intro v hv
  have hm := (mem_pick (Hit G x y z) v).mp hv
  rcases hm with h₁ | h₂ | h₃
  · exact ⟨x, by simp, y, by simp,
      h.1.ne, h₁.1.symm, h₁.2.symm⟩
  · exact ⟨y, by simp, z, by simp,
      h.2.2.ne, h₂.1.symm, h₂.2.symm⟩
  · exact ⟨z, by simp, x, by simp,
      h.2.1.ne.symm, h₃.1.symm, h₃.2.symm⟩

end Basic

/-! ================================================================
    ЧАСТЬ I. ВЕСОВОЙ ДВОЙНОЙ ПОДСЧЁТ
    ================================================================ -/

section Weighted

variable {V : Type*} [Fintype V]

def fee (d : ℝ) : ℝ :=
  1 / (4 * d)

def variance (d : ℝ) : ℝ :=
  (d - 1 / 2) ^ 2 / d

def edgeWeight (x y : ℝ) : ℝ :=
  1 - fee x - fee y

theorem variance_nonneg {d : ℝ} (hd : 0 < d) :
    0 ≤ variance d :=
  div_nonneg (sq_nonneg _) hd.le

theorem fee_identity {d : ℝ} (hd : 0 < d) :
    fee d = variance d - d + 1 := by
  unfold fee variance
  field_simp
  ring

variable (G : SimpleGraph V)

def arcSum (f : V → V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, if G.Adj x y then f x y else 0

def triSum (f : V → V → V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, ∑ z : V,
    if Tri G x y z then f x y z else 0

def quadSum (f : V → V → V → V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, ∑ z : V, ∑ w : V,
    if Quad G x y z w then f x y z w else 0

def Dense : Prop :=
  order V ^ 2 < 2 * arcSum G (fun _ _ => 1)

def pval (x y : V) : ℝ :=
  edgeWeight (deg G x) (deg G y)

def ratio (x y : V) : ℝ :=
  pval G x y / book G x y

def score (x y z : V) : ℝ :=
  ratio G x y + ratio G y z + ratio G z x

theorem dense_nonempty (hd : Dense G) :
    Nonempty V := by
  by_contra h
  have : IsEmpty V := not_nonempty_iff.mp h
  simp [Dense, arcSum, order] at hd

theorem arc_swap (f : V → V → ℝ) :
    arcSum G (fun x y => f y x) = arcSum G f := by
  unfold arcSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have h : G.Adj y x ↔ G.Adj x y :=
    ⟨fun e => e.symm, fun e => e.symm⟩
  simp only [h]

theorem tri_cycle (f : V → V → V → ℝ) :
    triSum G (fun x y z => f y z x) = triSum G f := by
  unfold triSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro x _
  simp only [tri_rot_iff G x y z]

theorem quad_cycle (f : V → V → V → V → ℝ) :
    quadSum G (fun x y z w => f y z w x) =
      quadSum G f := by
  unfold quadSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro x _
  simp only [quad_rot_iff G x y z w]

theorem arc_fee_bound [Nonempty V] :
    arcSum G (fun x _ => fee (deg G x)) ≤ order V ^ 2 / 4 := by
  have hn := order_pos V
  have hh :
      arcSum G (fun x _ => fee (deg G x)) ≤
        ∑ _x : V, order V / 4 := by
    unfold arcSum
    apply Finset.sum_le_sum
    intro x _
    rw [sum_scale (fun y => G.Adj x y) (fee (deg G x))]
    change order V * (deg G x * fee (deg G x)) ≤ order V / 4
    have hd : 0 ≤ deg G x := mass_nonneg _
    rcases hd.eq_or_lt with he | hp
    · rw [← he, zero_mul, mul_zero]
      exact div_nonneg hn.le (by norm_num)
    · have hc : deg G x * fee (deg G x) = 1 / 4 := by
        unfold fee
        field_simp
      rw [hc]
      linarith
  have he :
      (∑ _x : V, order V / 4) = order V ^ 2 / 4 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change order V * (order V / 4) = order V ^ 2 / 4
    ring
  exact hh.trans_eq he

theorem total_weight_positive [Nonempty V] (hd : Dense G) :
    0 < arcSum G (pval G) := by
  have ha := arc_fee_bound G
  have hb := arc_swap G (fun x _ => fee (deg G x))
  have he :
      arcSum G (pval G) =
        arcSum G (fun _ _ => 1) -
        arcSum G (fun x _ => fee (deg G x)) -
        arcSum G (fun _ y => fee (deg G y)) := by
    unfold arcSum
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : G.Adj x y <;>
      simp [h, pval, edgeWeight]
  unfold Dense at hd
  linarith

theorem weight_identity [Nonempty V] {x y : V}
    (h : G.Adj x y) :
    pval G x y =
      book G x y - miss G x y -
      variance (deg G x) - variance (deg G y) := by
  have h₁ := fee_identity (deg_pos G h)
  have h₂ := fee_identity (deg_pos G h.symm)
  have h₃ := pair_identity G x y
  unfold pval edgeWeight
  linarith

theorem weight_le_book_minus_miss [Nonempty V] {x y : V}
    (h : G.Adj x y) :
    pval G x y ≤ book G x y - miss G x y := by
  rw [weight_identity G h]
  have h₁ := variance_nonneg (deg_pos G h)
  have h₂ := variance_nonneg (deg_pos G h.symm)
  linarith

/-!
  При положительной книге сокращение знаменателя является точным
  независимо от знака веса ребра.

  При нулевой книге вес ребра неположителен.
-/

theorem weight_le_book_mul_ratio [Nonempty V] {x y : V}
    (h : G.Adj x y) :
    pval G x y ≤ book G x y * ratio G x y := by
  have hc := book_nonneg G x y
  rcases hc.eq_or_lt with he | hp
  · have hw := weight_le_book_minus_miss G h
    have hm := miss_nonneg G x y
    rw [← he, zero_mul]
    linarith
  · apply le_of_eq
    unfold ratio
    field_simp

/-!
  Суммирование по третьей вершине вносит множитель order V.
  Один и тот же множитель применяется ко всей сумме весов.
-/

theorem lifted_weight_positive [Nonempty V] (hd : Dense G) :
    0 < triSum G (fun x y _ => ratio G x y) := by
  have hn := order_pos V
  have ht := total_weight_positive G hd
  have hle :
      order V * arcSum G (pval G) ≤
        triSum G (fun x y _ => ratio G x y) := by
    unfold arcSum triSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    by_cases h : G.Adj x y
    · have he : Tri G x y = Both G x y := by
        funext z
        simp [Tri, Both, h]
      rw [if_pos h, sum_scale (Tri G x y) (ratio G x y), he]
      change order V * pval G x y ≤
        order V * (book G x y * ratio G x y)
      exact mul_le_mul_of_nonneg_left
        (weight_le_book_mul_ratio G h) hn.le
    · simp [Tri, h]
  exact lt_of_lt_of_le (mul_pos hn ht) hle

end Weighted


/-! ================================================================
    ЧАСТЬ II. БЕЗУСЛОВНЫЕ ЭКСТРЕМАЛЬНЫЕ ГРАНИЦЫ ДЛЯ ЗАДАЧИ #1034
    ================================================================ -/

section ExtremalBounds

set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

variable {V : Type*} [Fintype V]

theorem arcSum_one_eq_twice_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    arcSum G (fun _ _ => 1) = 2 * (G.edgeFinset.card : ℝ) := by
  have hdeg : ∀ x : V,
      (∑ y : V, if G.Adj x y then (1 : ℝ) else 0) = (G.degree x : ℝ) := by
    intro x
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun y => G.Adj x y) = G.neighborFinset x := by
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  have hsum : arcSum G (fun _ _ => 1) = ((∑ x : V, G.degree x : ℕ) : ℝ) := by
    unfold arcSum
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun x _ => by simpa using hdeg x)
  rw [hsum, G.sum_degrees_eq_twice_card_edges]
  push_cast
  ring

theorem dense_of_four_mul_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : (Fintype.card V) ^ 2 < 4 * G.edgeFinset.card) :
    Dense G := by
  unfold Dense order
  rw [arcSum_one_eq_twice_edges G]
  have hr : ((Fintype.card V : ℝ) ^ 2) < 4 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast h
  linarith

theorem triSum_lift [Nonempty V] (G : SimpleGraph V) (g : V → V → ℝ) :
    triSum G (fun x y _ => g x y) =
      order V * arcSum G (fun x y => book G x y * g x y) := by
  unfold triSum arcSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : G.Adj x y
  · have he : Tri G x y = Both G x y := by
      funext z
      simp [Tri, Both, h]
    rw [if_pos h, sum_scale (Tri G x y) (g x y), he]
    rfl
  · simp [Tri, h]

theorem arcSum_miss_lt_book [Nonempty V] (G : SimpleGraph V) (hd : Dense G) :
    arcSum G (miss G) < arcSum G (book G) := by
  have hp := total_weight_positive G hd
  have hle : arcSum G (pval G) ≤
      arcSum G (book G) - arcSum G (miss G) := by
    unfold arcSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro y _
    by_cases h : G.Adj x y
    · simp only [if_pos h]
      exact weight_le_book_minus_miss G h
    · simp [h]
  linarith

theorem arcSum_miss_nonneg (G : SimpleGraph V) :
    0 ≤ arcSum G (miss G) := by
  unfold arcSum
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split_ifs
  · exact miss_nonneg G x y
  · norm_num

theorem exists_tri_of_pos_book [Nonempty V] (G : SimpleGraph V) {x y : V}
    (hxy : G.Adj x y) (hb : 0 < book G x y) :
    ∃ z : V, Tri G x y z := by
  unfold book at hb
  rw [mass_card] at hb
  have hn := order_pos V
  have hpos : (0 : ℝ) < ((pick (Both G x y)).card : ℝ) := by
    by_contra hle
    push Not at hle
    have hdiv : ((pick (Both G x y)).card : ℝ) / order V ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle hn.le
    linarith
  have hcard : 0 < (pick (Both G x y)).card := by exact_mod_cast hpos
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
  have hboth := (mem_pick (Both G x y) z).mp hz
  exact ⟨z, hxy, hboth.1, hboth.2⟩

/-- **Общая конечная оценка `4 |Y_T| > n + 6` (без флаг-алгебр, для всех конечных `n`)**:
в любом графе с `4 |E(G)| > |V|^2` существует треугольник `T` и множество `Y` его двойных
соседей (`JoinedToTwo G T Y`) мощности строго больше `(n + 6) / 4`. -/
theorem erdos_1034_general_quarter_plus_six [DecidableEq V]
    (G : SimpleGraph V) (hd : Dense G) :
    ∃ T Y : Finset V,
      G.IsNClique 3 T ∧
      JoinedToTwo G T Y ∧
      (Fintype.card V : ℝ) + 6 < 4 * (Y.card : ℝ) := by
  haveI : Nonempty V := dense_nonempty G hd
  have hn : 0 < order V := order_pos V
  have hmb := arcSum_miss_lt_book G hd
  have hm0 := arcSum_miss_nonneg G
  have hb_pos : 0 < arcSum G (book G) := lt_of_le_of_lt hm0 hmb
  have htri1 : triSum G (fun _ _ _ => 1) = order V * arcSum G (book G) := by
    simpa [mul_one] using triSum_lift G (fun _ _ => (1 : ℝ))
  have hN3 : 0 < triSum G (fun _ _ _ => 1) := by
    rw [htri1]
    exact mul_pos hn hb_pos
  by_contra hno
  push Not at hno
  let a : ℝ := 1 / 4 + 3 / (2 * order V)
  have hy_bound : ∀ x y z : V, Tri G x y z → yval G x y z ≤ a := by
    intro x y z ht
    have hcard := hno {x, y, z} (pick (Hit G x y z))
      (triangle_clique G ht) (hit_joined G ht)
    unfold yval a
    rw [mass_card]
    have hcard' : ((pick (Hit G x y z)).card : ℝ) ≤ (order V + 6) / 4 := by
      unfold order
      linarith
    calc ((pick (Hit G x y z)).card : ℝ) / order V
        ≤ ((order V + 6) / 4) / order V :=
          div_le_div_of_nonneg_right hcard' hn.le
      _ = 1 / 4 + 3 / (2 * order V) := by
          field_simp
          ring
  -- Из `0 < arcSum G (book G)` существует хотя бы один треугольник, откуда `2 / n < a`
  have hex_tri : ∃ x y z : V, Tri G x y z := by
    by_contra hnone
    push Not at hnone
    have hzero : triSum G (fun _ _ _ => 1) = 0 := by
      unfold triSum
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.sum_eq_zero
      intro z _
      simp [hnone x y z]
    linarith
  obtain ⟨x₀, y₀, z₀, ht₀⟩ := hex_tri
  have ha2_pos : 0 < a - 2 / order V := by
    have hb0 := book_pos G ht₀
    have hbp := book_plus_two G ht₀
    have hy0 := hy_bound x₀ y₀ z₀ ht₀
    linarith
  have hbm_le : arcSum G (fun x y => book G x y * miss G x y) ≤
      (a - 2 / order V) * arcSum G (miss G) := by
    unfold arcSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    by_cases hxy : G.Adj x y
    · simp only [if_pos hxy]
      have hm_nn := miss_nonneg G x y
      rcases (book_nonneg G x y).eq_or_lt with hbz | hbp
      · rw [← hbz, zero_mul]
        exact mul_nonneg ha2_pos.le hm_nn
      · obtain ⟨z, htz⟩ := exists_tri_of_pos_book G hxy hbp
        have hbp2 := book_plus_two G htz
        have hyz := hy_bound x y z htz
        exact mul_le_mul_of_nonneg_right (by linarith) hm_nn
    · simp [hxy]
  have hupper : 3 * triSum G (fun x y _ => miss G x y) <
      3 * (a - 2 / order V) * triSum G (fun _ _ _ => 1) := by
    rw [triSum_lift G (miss G), htri1]
    have h1 : order V * arcSum G (fun x y => book G x y * miss G x y) ≤
        order V * ((a - 2 / order V) * arcSum G (miss G)) :=
      mul_le_mul_of_nonneg_left hbm_le hn.le
    have h2 : (a - 2 / order V) * arcSum G (miss G) <
        (a - 2 / order V) * arcSum G (book G) :=
      mul_lt_mul_of_pos_left hmb ha2_pos
    have h3 : order V * ((a - 2 / order V) * arcSum G (miss G)) <
        order V * ((a - 2 / order V) * arcSum G (book G)) :=
      mul_lt_mul_of_pos_left h2 hn
    linarith
  have hlower : (1 - a) * triSum G (fun _ _ _ => 1) ≤
      3 * triSum G (fun x y _ => miss G x y) := by
    have hpt : triSum G (fun _ _ _ => 1 - a) ≤
        triSum G (fun x y z => miss G x y + miss G y z + miss G z x) := by
      unfold triSum
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro z _
      by_cases ht : Tri G x y z
      · simp only [if_pos ht]
        have hid := (triangle_identities G x y z).2.2
        have hz := z_nonneg G x y z
        have hy := hy_bound x y z ht
        linarith
      · simp [ht]
    have hconst : triSum G (fun _ _ _ => 1 - a) =
        (1 - a) * triSum G (fun _ _ _ => 1) := by
      unfold triSum
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> ring
    have hsplit : triSum G (fun x y z => miss G x y + miss G y z + miss G z x) =
        3 * triSum G (fun x y _ => miss G x y) := by
      have hc1 := tri_cycle G (fun x y _ => miss G x y)
      have hc2 := tri_cycle G (fun x y z => miss G y z)
      have hadd : triSum G (fun x y z => miss G x y + miss G y z + miss G z x) =
          triSum G (fun x y _ => miss G x y) +
          triSum G (fun x y z => miss G y z) +
          triSum G (fun x y z => miss G z x) := by
        unfold triSum
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro z _
        split_ifs <;> ring
      linarith
    linarith
  have hlt : (1 - a) * triSum G (fun _ _ _ => 1) <
      3 * (a - 2 / order V) * triSum G (fun _ _ _ => 1) :=
    lt_of_le_of_lt hlower hupper
  have hcoef : 1 - a < 3 * (a - 2 / order V) :=
    lt_of_mul_lt_mul_right hlt hN3.le
  have heq : 3 * (a - 2 / order V) = 1 - a := by
    unfold a
    field_simp
    ring
  linarith

/-! Вспомогательные леммы для метода положительного `score G x y z` (разделы IV и V). -/

theorem exists_pos_score [Nonempty V] (G : SimpleGraph V) (hd : Dense G) :
    ∃ x y z : V, Tri G x y z ∧ 0 < score G x y z := by
  have hl := lifted_weight_positive G hd
  have hc1 := tri_cycle G (fun x y _ => ratio G x y)
  have hc2 := tri_cycle G (fun x y z => ratio G y z)
  have hsum : triSum G (score G) = 3 * triSum G (fun x y _ => ratio G x y) := by
    have hadd : triSum G (score G) =
        triSum G (fun x y _ => ratio G x y) +
        triSum G (fun x y z => ratio G y z) +
        triSum G (fun x y z => ratio G z x) := by
      unfold triSum score
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> ring
    linarith
  have hpos : 0 < triSum G (score G) := by linarith
  by_contra hno
  push Not at hno
  have hle : triSum G (score G) ≤ 0 := by
    unfold triSum
    apply Finset.sum_nonpos
    intro x _
    apply Finset.sum_nonpos
    intro y _
    apply Finset.sum_nonpos
    intro z _
    by_cases ht : Tri G x y z
    · simp only [if_pos ht]
      exact hno x y z ht
    · simp [ht]
  linarith

theorem no_two_positive_edges {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hd : u + v + w ≤ Real.sqrt 2)
    (huv : 0 < edgeWeight u v) (huw : 0 < edgeWeight u w) :
    False := by
  let r2 := Real.sqrt 2
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)
  have huv' : u + v < 4 * u * v := by
    unfold edgeWeight fee at huv
    have h1 : 1 / (4 * u) + 1 / (4 * v) < 1 := by linarith
    have h4 : 0 < 4 * u * v := by positivity
    have h2 : (1 / (4 * u) + 1 / (4 * v)) * (4 * u * v) < 1 * (4 * u * v) :=
      mul_lt_mul_of_pos_right h1 h4
    have he : (1 / (4 * u) + 1 / (4 * v)) * (4 * u * v) = v + u := by
      field_simp
    linarith
  have huw' : u + w < 4 * u * w := by
    unfold edgeWeight fee at huw
    have h1 : 1 / (4 * u) + 1 / (4 * w) < 1 := by linarith
    have h4 : 0 < 4 * u * w := by positivity
    have h2 : (1 / (4 * u) + 1 / (4 * w)) * (4 * u * w) < 1 * (4 * u * w) :=
      mul_lt_mul_of_pos_right h1 h4
    have he : (1 / (4 * u) + 1 / (4 * w)) * (4 * u * w) = w + u := by
      field_simp
    linarith
  have hsum_lt : 2 * v * w + u * w + u * v < 8 * (u * v * w) := by
    have m1 := mul_lt_mul_of_pos_right huv' hw
    have m2 := mul_lt_mul_of_pos_right huw' hv
    linarith
  have hsq : 0 ≤ w * (r2 * v - u) ^ 2 + v * (r2 * w - u) ^ 2 + u * (v - w) ^ 2 := by
    positivity
  have hid : (u + v + w) * (2 * v * w + u * w + u * v) - (6 + 4 * r2) * (u * v * w) =
      w * (r2 * v - u) ^ 2 + v * (r2 * w - u) ^ 2 + u * (v - w) ^ 2 := by
    linear_combination -(v ^ 2 * w + v * w ^ 2) * hr2_sq
  have hlow : (6 + 4 * r2) * (u * v * w) ≤ (u + v + w) * (2 * v * w + u * w + u * v) := by
    linarith
  have hmid : (u + v + w) * (2 * v * w + u * w + u * v) < r2 * (8 * (u * v * w)) := by
    have hpos2 : 0 < 2 * v * w + u * w + u * v := by positivity
    calc (u + v + w) * (2 * v * w + u * w + u * v)
        ≤ r2 * (2 * v * w + u * w + u * v) :=
          mul_le_mul_of_nonneg_right hd hpos2.le
      _ < r2 * (8 * (u * v * w)) :=
          mul_lt_mul_of_pos_left hsum_lt hr2_pos
  have huvw : 0 < u * v * w := by positivity
  have h64 : 6 + 4 * r2 < 8 * r2 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt hlow (by linarith)) huvw.le
  have h6 : 6 < 4 * r2 := by linarith
  nlinarith

theorem edgeWeight_symm (u v : ℝ) : edgeWeight u v = edgeWeight v u := by
  unfold edgeWeight
  ring

theorem book_symm (G : SimpleGraph V) (x y : V) : book G x y = book G y x := by
  unfold book
  congr 1
  funext v
  apply propext
  unfold Both
  tauto

theorem score_rot (G : SimpleGraph V) (x y z : V) :
    score G y z x = score G x y z := by
  unfold score
  ring

theorem dsum_rot (G : SimpleGraph V) (x y z : V) :
    dsum G y z x = dsum G x y z := by
  unfold dsum
  ring

theorem unique_pos_edge_rot [Nonempty V] (G : SimpleGraph V) {x y z : V}
    (ht : Tri G x y z) (hs : 0 < score G x y z)
    (hd : dsum G x y z ≤ Real.sqrt 2) :
    ∃ a b c : V,
      Tri G a b c ∧
      yval G a b c = yval G x y z ∧
      tval G a b c = tval G x y z ∧
      dsum G a b c = dsum G x y z ∧
      0 < score G a b c ∧
      0 < pval G a b ∧
      pval G b c ≤ 0 ∧
      pval G c a ≤ 0 := by
  have hx : 0 < deg G x := deg_pos G ht.1
  have hy : 0 < deg G y := deg_pos G ht.1.symm
  have hz : 0 < deg G z := deg_pos G ht.2.1.symm
  have hbxy : 0 < book G x y := book_pos G ht
  have hbyz : 0 < book G y z := book_pos G (tri_rot G ht)
  have hbzx : 0 < book G z x := book_pos G (tri_rot G (tri_rot G ht))
  have hpos_one : 0 < pval G x y ∨ 0 < pval G y z ∨ 0 < pval G z x := by
    by_contra hnone
    push Not at hnone
    have r1 : ratio G x y ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnone.1 hbxy.le
    have r2 : ratio G y z ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnone.2.1 hbyz.le
    have r3 : ratio G z x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnone.2.2 hbzx.le
    unfold score at hs
    linarith
  rcases hpos_one with h1 | h2 | h3
  · refine ⟨x, y, z, ht, rfl, rfl, rfl, hs, h1, ?_, ?_⟩
    · by_contra hbc
      push Not at hbc
      exact no_two_positive_edges hy hx hz (by unfold dsum at hd; linarith)
        (by unfold pval at h1; rwa [edgeWeight_symm]) hbc
    · by_contra hca
      push Not at hca
      exact no_two_positive_edges hx hy hz hd h1
        (by unfold pval at hca; rwa [edgeWeight_symm])
  · have ht1 := tri_rot G ht
    refine ⟨y, z, x, ht1, (y_rot G x y z).symm, (t_rot G x y z).symm,
      dsum_rot G x y z, by rwa [score_rot], h2, ?_, ?_⟩
    · by_contra hzx
      push Not at hzx
      exact no_two_positive_edges hz hy hx (by unfold dsum at hd; linarith)
        (by unfold pval at h2; rwa [edgeWeight_symm]) hzx
    · by_contra hxy
      push Not at hxy
      exact no_two_positive_edges hy hz hx (by unfold dsum at hd; linarith) h2
        (by unfold pval at hxy; rwa [edgeWeight_symm])
  · have ht2 := tri_rot G (tri_rot G ht)
    refine ⟨z, x, y, ht2,
      (y_rot G y z x).symm.trans (y_rot G x y z).symm,
      (t_rot G y z x).symm.trans (t_rot G x y z).symm,
      (dsum_rot G y z x).trans (dsum_rot G x y z),
      by rwa [score_rot, score_rot], h3, ?_, ?_⟩
    · by_contra hxy
      push Not at hxy
      exact no_two_positive_edges hx hz hy (by unfold dsum at hd; linarith)
        (by unfold pval at h3; rwa [edgeWeight_symm]) hxy
    · by_contra hyz
      push Not at hyz
      exact no_two_positive_edges hz hx hy (by unfold dsum at hd; linarith) h3
        (by unfold pval at hyz; rwa [edgeWeight_symm])

theorem pos_edge_ratio_bound [Nonempty V] (G : SimpleGraph V) {a b : V}
    (hab : G.Adj a b) (hp : 0 < pval G a b) :
    1 < deg G a + deg G b ∧
    deg G a + deg G b - 1 ≤ book G a b ∧
    ratio G a b ≤ 1 / (deg G a + deg G b) := by
  let u := deg G a
  let v := deg G b
  have hu : 0 < u := deg_pos G hab
  have hv : 0 < v := deg_pos G hab.symm
  have huv4 : 4 * u * v ≤ (u + v) ^ 2 := by
    have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
    linarith
  have huv_lt : u + v < 4 * u * v := by
    unfold pval edgeWeight fee at hp
    have h1 : 1 / (4 * u) + 1 / (4 * v) < 1 := by linarith
    have h4 : 0 < 4 * u * v := by positivity
    have h2 : (1 / (4 * u) + 1 / (4 * v)) * (4 * u * v) < 1 * (4 * u * v) :=
      mul_lt_mul_of_pos_right h1 h4
    have he : (1 / (4 * u) + 1 / (4 * v)) * (4 * u * v) = v + u := by
      field_simp
    linarith
  have hs1 : 1 < u + v := by nlinarith
  have hbook : u + v - 1 ≤ book G a b := by
    have hpi := pair_identity G a b
    have hm := miss_nonneg G a b
    linarith
  have hpval_le : pval G a b ≤ (u + v - 1) / (u + v) := by
    unfold pval edgeWeight fee
    have hsum : 1 / (4 * u) + 1 / (4 * v) = (u + v) / (4 * u * v) := by
      field_simp
      ring
    change 1 - 1 / (4 * u) - 1 / (4 * v) ≤ (u + v - 1) / (u + v)
    rw [sub_sub, hsum]
    have hdiv : 1 / (u + v) ≤ (u + v) / (4 * u * v) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hid : 1 - 1 / (u + v) = (u + v - 1) / (u + v) := by
      field_simp
    linarith
  have hbook_pos : 0 < book G a b := by linarith
  have hrat : ratio G a b ≤ 1 / (u + v) := by
    unfold ratio
    have h1 : pval G a b / book G a b ≤ ((u + v - 1) / (u + v)) / book G a b :=
      div_le_div_of_nonneg_right hpval_le hbook_pos.le
    have h2 : ((u + v - 1) / (u + v)) / book G a b ≤
        ((u + v - 1) / (u + v)) / (u + v - 1) := by
      apply div_le_div_of_nonneg_left _ (by linarith) hbook
      exact div_nonneg (by linarith) (by positivity)
    have h3 : ((u + v - 1) / (u + v)) / (u + v - 1) = 1 / (u + v) := by
      have hne : u + v - 1 ≠ 0 := by linarith
      field_simp
    linarith
  exact ⟨hs1, hbook, hrat⟩

/-- **Безусловная нижняя оценка суммы степеней треугольника `> ((1 + √3)/2) n`**:
в любом графе с `Dense G` (`4 |E(G)| > |V|^2`) существует треугольник `x, y, z`, для которого
сумма нормированных степеней строго превышает `(1 + √3) / 2 ≈ 1.366025`. -/
theorem erdos_1034_degree_sum_bound (G : SimpleGraph V) (hd : Dense G) :
    ∃ x y z : V, Tri G x y z ∧ (1 + Real.sqrt 3) / 2 < dsum G x y z := by
  haveI : Nonempty V := dense_nonempty G hd
  obtain ⟨x, y, z, ht, hs⟩ := exists_pos_score G hd
  by_contra hno
  push Not at hno
  have hxy_le := hno x y z ht
  let r := (Real.sqrt 3 - 1) / 2
  have hr_sq : 2 * r ^ 2 + 2 * r = 1 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    unfold r
    linear_combination (1 / 2) * h3
  have hr_pos : 0 < r := by
    have h3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    unfold r
    linarith
  have h1r_le_r2 : (1 + Real.sqrt 3) / 2 ≤ Real.sqrt 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr2_gt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h6 : 4 * Real.sqrt 2 < 6 := by nlinarith
    have hsq : (3 : ℝ) ≤ (2 * Real.sqrt 2 - 1) ^ 2 := by linarith
    have hle3 : Real.sqrt 3 ≤ 2 * Real.sqrt 2 - 1 := by
      calc Real.sqrt 3 ≤ Real.sqrt ((2 * Real.sqrt 2 - 1) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = 2 * Real.sqrt 2 - 1 := Real.sqrt_sq (by linarith)
    linarith
  obtain ⟨a, b, c, htabc, _, _, hd_eq, hscore, hpab, hpbc, hpca⟩ :=
    unique_pos_edge_rot G ht hs (hxy_le.trans h1r_le_r2)
  have hd_abc : dsum G a b c ≤ 1 + r := by
    rw [hd_eq]
    have he : (1 + Real.sqrt 3) / 2 = 1 + r := by
      unfold r
      ring
    linarith
  obtain ⟨hs1, _, hrat_ab⟩ := pos_edge_ratio_bound G htabc.1 hpab
  let u := deg G a
  let v := deg G b
  let w := deg G c
  let s := u + v
  have hu : 0 < u := deg_pos G htabc.1
  have hv : 0 < v := deg_pos G htabc.1.symm
  have hw : 0 < w := deg_pos G htabc.2.1.symm
  have hsw : s + w ≤ 1 + r := hd_abc
  have hw_lt_r : w < r := by linarith
  let A := -pval G c a
  let B := -pval G b c
  have hA0 : 0 ≤ A := by unfold A; linarith
  have hB0 : 0 ≤ B := by unfold B; linarith
  have hAB_low : 1 / (2 * w) + 1 / s - 2 ≤ A + B := by
    have hp_ca : A = 1 / (4 * w) + 1 / (4 * u) - 1 := by
      unfold A pval edgeWeight fee
      ring
    have hp_bc : B = 1 / (4 * v) + 1 / (4 * w) - 1 := by
      unfold B pval edgeWeight fee
      ring
    have hcauchy : 1 / s ≤ 1 / (4 * u) + 1 / (4 * v) := by
      have he : 1 / (4 * u) + 1 / (4 * v) = s / (4 * u * v) := by
        unfold s
        field_simp
        ring
      rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
      unfold s
      linarith
    have hw2 : 1 / (4 * w) + 1 / (4 * w) = 1 / (2 * w) := by
      simp only [one_div, mul_inv]
      ring
    linarith
  have hs_le : s ≤ 1 + r - w := by linarith
  have h1rw_pos : 0 < 1 + r - w := by linarith
  have hinv_s : 1 / (1 + r - w) ≤ 1 / s :=
    one_div_le_one_div_of_le (by positivity) hs_le
  have hr_le_AB : r ≤ A + B := by
    have hpoly : 0 ≤ (1 + r + w) - (4 + 2 * r) * w * (1 + r - w) := by
      have hfac : (1 + r + w) - (4 + 2 * r) * w * (1 + r - w) =
          (r - w) * ((3 + 2 * r) - (4 + 2 * r) * w) - (2 * r ^ 2 + 2 * r - 1) := by
        ring
      rw [hfac, show 2 * r ^ 2 + 2 * r - 1 = 0 by linarith, sub_zero]
      have hr_half : r < 1 / 2 := by nlinarith
      have hf2 : 0 < (3 + 2 * r) - (4 + 2 * r) * w := by nlinarith
      exact mul_nonneg (by linarith) hf2.le
    have hfrac : r ≤ 1 / (2 * w) + 1 / (1 + r - w) - 2 := by
      have hden : 0 < 2 * w * (1 + r - w) := by positivity
      rw [ ← sub_nonneg ]
      have he : 1 / (2 * w) + 1 / (1 + r - w) - 2 - r =
          ((1 + r + w) - (4 + 2 * r) * w * (1 + r - w)) / (2 * w * (1 + r - w)) := by
        field_simp
        ring
      rw [he]
      exact div_nonneg hpoly hden.le
    linarith
  have hw_le_AB : w ≤ A + B := hw_lt_r.le.trans hr_le_AB
  have hbook_ca_pos : 0 < book G c a := book_pos G (tri_rot G (tri_rot G htabc))
  have hbook_bc_pos : 0 < book G b c := book_pos G (tri_rot G htabc)
  have hbook_ca_le : book G c a ≤ w := by
    rw [book_symm G c a]
    exact book_le_deg_right G a c
  have hbook_bc_le : book G b c ≤ w := book_le_deg_right G b c
  have hrat_ca : A / w ≤ -ratio G c a := by
    have he : -ratio G c a = A / book G c a := by
      unfold ratio A
      ring
    rw [he]
    exact div_le_div_of_nonneg_left hA0 hbook_ca_pos hbook_ca_le
  have hrat_bc : B / w ≤ -ratio G b c := by
    have he : -ratio G b c = B / book G b c := by
      unfold ratio B
      ring
    rw [he]
    exact div_le_div_of_nonneg_left hB0 hbook_bc_pos hbook_bc_le
  have hsum_neg : 1 ≤ -ratio G c a - ratio G b c := by
    have h1 : 1 ≤ (A + B) / w := (le_div_iff₀ hw).mpr (by linarith)
    have h2 : (A + B) / w = A / w + B / w := add_div A B w
    linarith
  have hrat_lt1 : ratio G a b < 1 := by
    have h1s : 1 / s < 1 := (div_lt_one (by positivity)).mpr hs1
    exact lt_of_le_of_lt hrat_ab h1s
  unfold score at hscore
  linarith

theorem tval_zero_of_cliqueFree4 [DecidableEq V]
    (G : SimpleGraph V) (hcf : G.CliqueFree 4)
    {x y z : V} (ht : Tri G x y z) :
    tval G x y z = 0 := by
  unfold tval
  rw [mass_card]
  suffices h : pick (AllThree G x y z) = ∅ by
    simp [h]
  ext w
  simp only [mem_pick, Finset.notMem_empty, iff_false]
  intro hall
  have hnot_mem : w ∉ ({x, y, z} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact G.ne_of_adj hall.1 rfl
    · exact G.ne_of_adj hall.2.1 rfl
    · exact G.ne_of_adj hall.2.2 rfl
  have hcl3 := triangle_clique G ht
  have hcl4 : G.IsNClique 4 (insert w ({x, y, z} : Finset V)) := by
    rw [SimpleGraph.isNClique_iff] at hcl3 ⊢
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      change u ∈ (insert w ({x, y, z} : Finset V)) at hu
      change v ∈ (insert w ({x, y, z} : Finset V)) at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hwx := hall.1.symm
      have hwy := hall.2.1.symm
      have hwz := hall.2.2.symm
      have hxw := hall.1
      have hyw := hall.2.1
      have hzw := hall.2.2
      have hxy := ht.1
      have hyx := ht.1.symm
      have hxz := ht.2.1
      have hzx := ht.2.1.symm
      have hyz := ht.2.2
      have hzy := ht.2.2.symm
      rcases hu with rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl <;>
        first | contradiction | assumption
    · rw [Finset.card_insert_of_notMem hnot_mem, hcl3.2]
  exact hcf _ hcl4

/-- **Безусловная конечная нижняя граница `|Y_T| > (√2 - 1) n` для `K_4`-свободных графов**:
в любом `K_4`-свободном графе (`G.CliqueFree 4`) с `Dense G` (`4 |E(G)| > |V|^2`) существует
треугольник `T` и множество `Y` его двойных соседей (`JoinedToTwo G T Y`) мощности строго
больше `(√2 - 1) |V| ≈ 0.41421356 |V|`. -/
private theorem k4_quadratic_nonneg {a s P : ℝ}
    (ha_sq : a ^ 2 + 2 * a = 1) (ha_pos : 0 < a) (h4a : 1 < 4 * a)
    (hs1 : 1 < s) (h1as_pos : 0 < 1 + a - s)
    (hP_lo : 4 / s ≤ P) (hP_hi : P < 4) :
    0 ≤ a / (1 + a - s) + a * P / 2 - 4 * a - P ^ 2 / 16 + P / (4 * s) - a ^ 2 := by
  have ha2 : a ^ 2 = 1 - 2 * a := by linarith
  let qfun : ℝ → ℝ := fun X =>
    a / (1 + a - s) + a * X / 2 - 4 * a - X ^ 2 / 16 + X / (4 * s) - (1 - 2 * a)
  rw [ha2]
  change 0 ≤ qfun P
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have h1as_ne : 1 + a - s ≠ 0 := h1as_pos.ne'
  have hden : 0 < s * (1 + a - s) := mul_pos hs_pos h1as_pos
  have hLR : 0 < 4 - 4 / s := by
    have : 4 / s < 4 := (div_lt_iff₀ hs_pos).mpr (by linarith)
    linarith
  have hqR : 0 ≤ qfun 4 := by
    have hprod : s * (1 + a - s) * qfun 4 = (s - 1) * (2 * s - (1 + a)) := by
      dsimp only [qfun]
      field_simp
      ring
    have ha_lt1 : a < 1 := by nlinarith
    have h2s : 0 < 2 * s - (1 + a) := by linarith
    have hrhs : 0 ≤ s * (1 + a - s) * qfun 4 := by
      rw [hprod]
      exact mul_nonneg (by linarith) h2s.le
    exact nonneg_of_mul_nonneg_right hrhs hden
  have hqL : 0 ≤ qfun (4 / s) := by
    have hsimp_L : qfun (4 / s) = a / (1 + a - s) + 2 * a / s - 2 * a - 1 := by
      dsimp only [qfun]
      ring
    have hprod : s * (1 + a - s) * qfun (4 / s) =
        (s - 1) * ((2 * a + 1) * s - (2 - 2 * a)) := by
      rw [hsimp_L]
      field_simp
      linear_combination (2 - 2 * s) * ha_sq
    have hlin : 0 < (2 * a + 1) * s - (2 - 2 * a) := by nlinarith
    have hrhs : 0 ≤ s * (1 + a - s) * qfun (4 / s) := by
      rw [hprod]
      exact mul_nonneg (by linarith) hlin.le
    exact nonneg_of_mul_nonneg_right hrhs hden
  have hinterp : (4 - 4 / s) * qfun P =
      (4 - P) * qfun (4 / s) + (P - 4 / s) * qfun 4 +
        (4 - 4 / s) * ((4 - P) * (P - 4 / s) / 16) := by
    dsimp only [qfun]
    ring
  have hRP : 0 ≤ 4 - P := by linarith
  have hPL : 0 ≤ P - 4 / s := by linarith
  have hrhs_nn : 0 ≤ (4 - 4 / s) * qfun P := by
    rw [hinterp]
    positivity
  exact nonneg_of_mul_nonneg_right hrhs_nn hLR

private theorem cauchy_inv_add {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    4 / (u + v) ≤ 1 / u + 1 / v := by
  have he : 1 / u + 1 / v = (u + v) / (u * v) := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
  linarith

private theorem ab_sum_and_diff_sq {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (-(1 - 1 / (4 * w) - 1 / (4 * u)) + -(1 - 1 / (4 * v) - 1 / (4 * w))) =
      (1 / w) / 2 + (1 / u + 1 / v) / 4 - 2 ∧
    (-(1 - 1 / (4 * w) - 1 / (4 * u)) - -(1 - 1 / (4 * v) - 1 / (4 * w))) ^ 2 =
      (1 / u + 1 / v) ^ 2 / 16 - (1 / u + 1 / v) / (4 * (u + v)) := by
  constructor
  · simp only [one_div, mul_inv]
    ring
  · have hs_ne : u + v ≠ 0 := by positivity
    have hu_ne : u ≠ 0 := hu.ne'
    have hv_ne : v ≠ 0 := hv.ne'
    have h1 : -(1 - 1 / (4 * w) - 1 / (4 * u)) - -(1 - 1 / (4 * v) - 1 / (4 * w)) =
        (1 / u - 1 / v) / 4 := by
      simp only [one_div, mul_inv]
      ring
    rw [h1]
    field_simp
    ring

private theorem cauchy_two_books {a A B c₁ c₂ : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc12_le : c₁ + c₂ ≤ a) (h4AB : (a - (A + B)) ^ 2 ≤ 4 * A * B) :
    1 ≤ A / c₁ + B / c₂ := by
  have hc12_pos : 0 < c₁ + c₂ := by positivity
  have hcauchy_c : a ≤ (c₁ + c₂) * (A / c₁ + B / c₂) := by
    have hexp : (c₁ + c₂) * (A / c₁ + B / c₂) =
        A + B + (A * c₂ / c₁ + B * c₁ / c₂) := by
      field_simp
      ring
    rw [hexp]
    let M := A * c₂ / c₁ + B * c₁ / c₂
    have hM0 : 0 ≤ M := by dsimp only [M]; positivity
    have hM_sq : 4 * A * B ≤ M ^ 2 := by
      have hidM : M ^ 2 - 4 * A * B = (A * c₂ / c₁ - B * c₁ / c₂) ^ 2 := by
        dsimp only [M]
        field_simp
        ring
      have hsqM : 0 ≤ (A * c₂ / c₁ - B * c₁ / c₂) ^ 2 := sq_nonneg _
      linarith
    by_cases hABa : a ≤ A + B
    · linarith
    · have hlt : A + B < a := lt_of_not_ge hABa
      have hsq_le : (a - (A + B)) ^ 2 ≤ M ^ 2 := le_trans h4AB hM_sq
      have hle_M : a - (A + B) ≤ M := by nlinarith
      linarith
  have h1 : a / (c₁ + c₂) ≤ A / c₁ + B / c₂ :=
    (div_le_iff₀ hc12_pos).mpr (by linarith)
  have h2 : 1 ≤ a / (c₁ + c₂) :=
    (le_div_iff₀ hc12_pos).mpr (by simpa only [one_mul] using hc12_le)
  linarith

theorem erdos_1034_k4_free_sqrt2_bound [DecidableEq V]
    (G : SimpleGraph V) (hcf : G.CliqueFree 4) (hd : Dense G) :
    ∃ T Y : Finset V,
      G.IsNClique 3 T ∧
      JoinedToTwo G T Y ∧
      (Real.sqrt 2 - 1) * (Fintype.card V : ℝ) < (Y.card : ℝ) := by
  haveI : Nonempty V := dense_nonempty G hd
  have hn : 0 < order V := order_pos V
  obtain ⟨x, y, z, ht, hs⟩ := exists_pos_score G hd
  by_contra hno
  push Not at hno
  let a : ℝ := Real.sqrt 2 - 1
  have ha_sq : a ^ 2 + 2 * a = 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    unfold a
    linear_combination h2
  have ha_pos : 0 < a := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    unfold a
    linarith
  have hy_xyz : yval G x y z ≤ a := by
    have hc := hno {x, y, z} (pick (Hit G x y z))
      (triangle_clique G ht) (hit_joined G ht)
    unfold yval
    rw [mass_card]
    apply (div_le_iff₀ hn).mpr
    unfold order
    linarith
  have ht0_xyz : tval G x y z = 0 := tval_zero_of_cliqueFree4 G hcf ht
  have hd_xyz : dsum G x y z ≤ Real.sqrt 2 := by
    have hid2 := (triangle_identities G x y z).2.1
    have hz0 := z_nonneg G x y z
    have h1a : 1 + a = Real.sqrt 2 := by unfold a; ring
    linarith
  obtain ⟨p, q, r, htpqr, hy_eq, ht_eq, hd_eq, hscore, hppq, hpqr, hprp⟩ :=
    unique_pos_edge_rot G ht hs hd_xyz
  have hy_le : yval G p q r ≤ a := by linarith
  have ht0 : tval G p q r = 0 := by linarith
  obtain ⟨hs1, hbook_pq, hrat_pq⟩ := pos_edge_ratio_bound G htpqr.1 hppq
  let u := deg G p
  let v := deg G q
  let w := deg G r
  let s := u + v
  have hu : 0 < u := deg_pos G htpqr.1
  have hv : 0 < v := deg_pos G htpqr.1.symm
  have hw : 0 < w := deg_pos G htpqr.2.1.symm
  have hsw : s + w ≤ 1 + a := by
    have hid2 := (triangle_identities G p q r).2.1
    have hz0 := z_nonneg G p q r
    unfold s u v w
    unfold dsum at hid2
    linarith
  have h1as_pos : 0 < 1 + a - s := by linarith
  have hw_le : w ≤ 1 + a - s := by linarith
  let P := 1 / u + 1 / v
  have hP_hi : P < 4 := by
    unfold pval edgeWeight fee at hppq
    unfold P u v
    have he : 1 / (4 * deg G p) + 1 / (4 * deg G q) = (1 / deg G p + 1 / deg G q) / 4 := by
      simp only [one_div, mul_inv]
      ring
    linarith
  have hP_lo : 4 / s ≤ P := cauchy_inv_add hu hv
  let A := -pval G r p
  let B := -pval G q r
  have hA0 : 0 ≤ A := by unfold A; linarith
  have hB0 : 0 ≤ B := by unfold B; linarith
  obtain ⟨hAB_eq, hdiff_sq⟩ :
      A + B = (1 / w) / 2 + P / 4 - 2 ∧
      (A - B) ^ 2 = P ^ 2 / 16 - P / (4 * s) :=
    ab_sum_and_diff_sq hu hv
  have hinv_w : 1 / (1 + a - s) ≤ 1 / w :=
    one_div_le_one_div_of_le hw hw_le
  have h4a : 1 < 4 * a := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr2 : 5 / 4 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    unfold a
    linarith
  have hq_quad : 0 ≤ a / (1 + a - s) + a * P / 2 - 4 * a - P ^ 2 / 16 + P / (4 * s) - a ^ 2 :=
    k4_quadratic_nonneg ha_sq ha_pos h4a hs1 h1as_pos hP_lo hP_hi
  have h2aAB : a ^ 2 ≤ 2 * a * (A + B) - (A - B) ^ 2 := by
    have hm : a / (1 + a - s) ≤ a * (1 / w) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv_w ha_pos.le
    rw [hAB_eq, hdiff_sq]
    linarith
  have h4AB : (a - (A + B)) ^ 2 ≤ 4 * A * B := by linarith
  let c₁ := book G r p
  let c₂ := book G q r
  have hc₁ : 0 < c₁ := book_pos G (tri_rot G (tri_rot G htpqr))
  have hc₂ : 0 < c₂ := book_pos G (tri_rot G htpqr)
  have hc12_le : c₁ + c₂ ≤ a := by
    have hid1 := (triangle_identities G p q r).1
    have hbpq_pos : 0 < book G p q := book_pos G htpqr
    unfold c₁ c₂
    linarith
  have hsum_ge1 : 1 ≤ A / c₁ + B / c₂ :=
    cauchy_two_books hA0 hB0 hc₁ hc₂ hc12_le h4AB
  have hneg_ratios : A / c₁ + B / c₂ = -ratio G r p - ratio G q r := by
    unfold ratio A B c₁ c₂
    ring
  have hrat_lt1 : ratio G p q < 1 :=
    lt_of_le_of_lt hrat_pq ((div_lt_one (by positivity)).mpr hs1)
  unfold score at hscore
  linarith

/-- Следствие в точной сигнатуре `4 * |E(G)| > |V|^2` для `FormalConjectures/ErdosProblems/1034.lean`
(`variants.k4_free` lower bound): во всяком `K_4`-свободном графе с `|V|^2 < 4 |E(G)|`
найдётся треугольник `T` и множество `Y` двойных соседей с `(√2 - 1) |V| < |Y|`. -/
theorem erdos_1034_k4_free_edges [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 4)
    (hm : (Fintype.card V) ^ 2 < 4 * G.edgeFinset.card) :
    ∃ T Y : Finset V,
      G.IsNClique 3 T ∧
      JoinedToTwo G T Y ∧
      (Real.sqrt 2 - 1) * (Fintype.card V : ℝ) < (Y.card : ℝ) :=
  erdos_1034_k4_free_sqrt2_bound G hcf (dense_of_four_mul_edges G hm)

theorem erdos_1034_general_quarter_edges [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : (Fintype.card V) ^ 2 < 4 * G.edgeFinset.card) :
    ∃ T Y : Finset V,
      G.IsNClique 3 T ∧
      JoinedToTwo G T Y ∧
      (Fintype.card V : ℝ) + 6 < 4 * (Y.card : ℝ) :=
  erdos_1034_general_quarter_plus_six G (dense_of_four_mul_edges G hm)

end ExtremalBounds

end Erdos1034DoubleNeighbors.Core
