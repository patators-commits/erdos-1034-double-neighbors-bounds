# Elementary Flag-Free Lower Bounds and `K_4`-Free `(√2 - 1) n` Progress on Erdős Problem #1034

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25634303.svg)](https://doi.org/10.5281/zenodo.25634303)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked `Lean 4.37.1` formalization (first presentation of these bounds, recorded as `original-proof` in `formalization.yaml`) advancing **Erdős–Faudree Problem #1034** on the number of vertices adjacent to at least two vertices of a triangle in graphs with $|E(G)| > |V|^2 / 4$. Proves unconditionally for **every finite $n$** (with zero flag-algebra SDP certificates) that every $K_4$-free graph satisfies $|Y| > (\sqrt{2} - 1) n \approx 0.41421356\,n$ (complementing Ma–Tang's $K_4$-free upper bound $(2\sqrt{3} - 3 + o(1)) n \approx 0.46410\,n$, and matching the `Fin n` / `G.edgeSet.ncard` statement format of Google DeepMind's `FormalConjectures/ErdosProblems/1034.lean` without importing external libraries), every general graph satisfies $4 |Y| > n + 6$, and some triangle has degree sum $> \frac{1 + \sqrt{3}}{2} n$.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

- `erdos_1034_k4_free_sqrt2_lower_bound` — `(√2 - 1) |V| < |Y|` for all finite `K_4`-free graphs with `|V|^2 < 4 |E(G)|`.
- `erdos_1034_k4_free_fin_ncard_lower_bound` — exact `Fin n` / `G.edgeSet.ncard` specialization matching `FormalConjectures/ErdosProblems/1034.lean`.
- `erdos_1034_general_quarter_lower_bound` — `|V| + 6 < 4 |Y|` for all finite graphs with `|V|^2 < 4 |E(G)|`.
- `erdos_1034_triangle_degree_sum_bound` — `((1 + √3) / 2) |V| < deg x + deg y + deg z`.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `Erdos1034DoubleNeighbors/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `Erdos1034DoubleNeighbors/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `Erdos1034DoubleNeighbors.lean` — top-level bridge connecting `Erdos1034DoubleNeighbors/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
