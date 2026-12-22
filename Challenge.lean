module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Finite Flag-Free Lower Bounds and `K_4`-Free `(√2 - 1) n` Threshold Progress on Erdős Problem #1034

Standalone statement surface formalizing unconditional all-finite-`n` lower bounds for Erdős–Faudree
Problem #1034 on the number of vertices joined to at least two vertices of a triangle in graphs
with `|E(G)| > |V|^2 / 4`, including the `(√2 - 1) n ≈ 0.41421356 n` lower bound for `K_4`-free
graphs, the general `(n + 6) / 4` lower bound, and the `((1 + √3) / 2) n` triangle degree-sum bound.
-/

namespace Erdos1034DoubleNeighbors

def JoinedToTwo {V : Type*} (G : SimpleGraph V) (T Y : Finset V) : Prop :=
  ∀ y ∈ Y, ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ G.Adj y u ∧ G.Adj y v


/-- **`K_4`-Free Finite Lower Bound (`(√2 - 1) |V| < |Y|`) for Erdős Problem #1034**:
every finite `K_4`-free graph `G` with `|V|^2 < 4 |E(G)|` contains a triangle `T` (`G.IsNClique 3 T`)
and a set `Y` of vertices each adjacent to at least two vertices of `T` (`JoinedToTwo G T Y`)
satisfying `(√2 - 1) |V| < |Y|`. -/
theorem erdos_1034_k4_free_sqrt2_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 4)
    (hm : (Fintype.card V) ^ 2 < 4 * G.edgeFinset.card) :
    ∃ T Y : Finset V,
      G.IsNClique 3 T ∧
      JoinedToTwo G T Y ∧
      (Real.sqrt 2 - 1) * (Fintype.card V : ℝ) < (Y.card : ℝ) := by
  sorry

/-- **`Fin n` / `edgeSet.ncard` Specialization Matching `FormalConjectures/ErdosProblems/1034.lean`**:
for every `n : ℕ` and every `K_4`-free graph `G : SimpleGraph (Fin n)` with `n^2 / 4 < |E(G)|`,
there exists a triangle `T` and a double-neighbor set `Y` with `(√2 - 1) n < |Y|`. -/
theorem erdos_1034_k4_free_fin_ncard_lower_bound (n : ℕ)
    (G : SimpleGraph (Fin n)) (hcf : G.CliqueFree 4)
    (hm : (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ)) :
    ∃ T : Finset (Fin n), G.IsNClique 3 T ∧ ∃ Y : Finset (Fin n),
      JoinedToTwo G T Y ∧
      (Real.sqrt 2 - 1) * (n : ℝ) < (Y.card : ℝ) := by
  sorry

/-- **General All-Finite-`n` Lower Bound (`|V| + 6 < 4 |Y|`) for Erdős Problem #1034**:
every finite graph `G` with `|V|^2 < 4 |E(G)|` contains a triangle `T` and a double-neighbor
set `Y` with `|V| + 6 < 4 |Y|` (strictly improving the `(1 / 6 - o(1)) n` book lower bound). -/
theorem erdos_1034_general_quarter_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : (Fintype.card V) ^ 2 < 4 * G.edgeFinset.card) :
    ∃ T Y : Finset V,
      G.IsNClique 3 T ∧
      JoinedToTwo G T Y ∧
      (Fintype.card V : ℝ) + 6 < 4 * (Y.card : ℝ) := by
  sorry

/-- **Triangle Degree-Sum Lower Bound (`((1 + √3) / 2) |V| < deg x + deg y + deg z`)**:
every finite graph `G` with `|V|^2 < 4 |E(G)|` contains a triangle `(x, y, z)` whose degree sum
strictly exceeds `((1 + √3) / 2) |V| ≈ 1.366025 |V|`. -/
theorem erdos_1034_triangle_degree_sum_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : (Fintype.card V) ^ 2 < 4 * G.edgeFinset.card) :
    ∃ x y z : V,
      G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      ((1 + Real.sqrt 3) / 2) * (Fintype.card V : ℝ) <
        (G.degree x : ℝ) + (G.degree y : ℝ) + (G.degree z : ℝ) := by
  sorry

end Erdos1034DoubleNeighbors
