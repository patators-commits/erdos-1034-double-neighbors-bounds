module

public import Erdos1034DoubleNeighbors.Defs
public import Erdos1034DoubleNeighbors.Core

@[expose] public section

namespace Erdos1034DoubleNeighbors

theorem erdos_1034_k4_free_sqrt2_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 4)
    (hm : (Fintype.card V) ^ 2 < 4 * G.edgeFinset.card) :
    ∃ T Y : Finset V,
      G.IsNClique 3 T ∧
      JoinedToTwo G T Y ∧
      (Real.sqrt 2 - 1) * (Fintype.card V : ℝ) < (Y.card : ℝ) :=
  Core.erdos_1034_k4_free_edges G hcf hm

theorem erdos_1034_k4_free_fin_ncard_lower_bound (n : ℕ)
    (G : SimpleGraph (Fin n)) (hcf : G.CliqueFree 4)
    (hm : (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ)) :
    ∃ T : Finset (Fin n), G.IsNClique 3 T ∧ ∃ Y : Finset (Fin n),
      JoinedToTwo G T Y ∧
      (Real.sqrt 2 - 1) * (n : ℝ) < (Y.card : ℝ) := by
  classical
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
  rw [hncard] at hm
  have hm_real : ((Fintype.card (Fin n) : ℝ) ^ 2) < 4 * (G.edgeFinset.card : ℝ) := by
    rw [Fintype.card_fin]
    linarith
  have hm_nat : (Fintype.card (Fin n)) ^ 2 < 4 * G.edgeFinset.card := by
    exact_mod_cast hm_real
  obtain ⟨T, Y, hT, hY, hlt⟩ := Core.erdos_1034_k4_free_edges G hcf hm_nat
  rw [Fintype.card_fin] at hlt
  exact ⟨T, hT, Y, hY, hlt⟩

theorem erdos_1034_general_quarter_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : (Fintype.card V) ^ 2 < 4 * G.edgeFinset.card) :
    ∃ T Y : Finset V,
      G.IsNClique 3 T ∧
      JoinedToTwo G T Y ∧
      (Fintype.card V : ℝ) + 6 < 4 * (Y.card : ℝ) :=
  Core.erdos_1034_general_quarter_edges G hm

private lemma core_deg_mul_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Core.deg G x * (Fintype.card V : ℝ) = (G.degree x : ℝ) := by
  unfold Core.deg
  rw [Core.mass_card]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold Core.order
  rw [div_mul_cancel₀ _ hn]
  have hf : Core.pick (fun v => G.Adj x v) = G.neighborFinset x := by
    ext v
    simp [Core.pick, SimpleGraph.mem_neighborFinset]
  rw [hf, SimpleGraph.card_neighborFinset_eq_degree]

theorem erdos_1034_triangle_degree_sum_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : (Fintype.card V) ^ 2 < 4 * G.edgeFinset.card) :
    ∃ x y z : V,
      G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      ((1 + Real.sqrt 3) / 2) * (Fintype.card V : ℝ) <
        (G.degree x : ℝ) + (G.degree y : ℝ) + (G.degree z : ℝ) := by
  have hd := Core.dense_of_four_mul_edges G hm
  haveI : Nonempty V := Core.dense_nonempty G hd
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  obtain ⟨x, y, z, ht, hsum⟩ := Core.erdos_1034_degree_sum_bound G hd
  refine ⟨x, y, z, ht.1, ht.2.1, ht.2.2, ?_⟩
  have hm_lt := mul_lt_mul_of_pos_right hsum hpos
  unfold Core.dsum at hm_lt
  rw [add_mul, add_mul, core_deg_mul_card G x, core_deg_mul_card G y, core_deg_mul_card G z] at hm_lt
  exact hm_lt

end Erdos1034DoubleNeighbors
