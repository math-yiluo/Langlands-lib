# Finite-dimensional spaces of functions

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockFiniteSpans`, namespace
`Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockFiniteSpans`. It states no `Prop`-valued
statement; it proves three lemmas of linear algebra used by the two-block Levi functional.

- `exists_reproducing`: a finite-dimensional space `S` of complex functions on a set `Y` has a
  reproducing system: a finite set `F ⊆ Y` and functions `e y ∈ S` with `v = ∑_{y ∈ F} v(y) e y`
  for every `v ∈ S`. The point evaluations restricted to `S` span the dual of `S` (Mathlib's
  `FiniteDimensional.mem_span_of_iInf_ker_le_ker`), so each coordinate functional of a basis is a
  finite combination of point evaluations.
- `exists_eval_combination`: consequently every linear map out of such an `S` is a finite
  combination of point evaluations.
- `sum_map_mul_eq`: if `∑_i α_i(x) β_i(y) = ∑_j α'_j(x) β'_j(y)` for all `x`, `y`, with `α_i, α'_j`
  in a space `A` and `β_i, β'_j` in a space `B`, then for linear functionals `L₁` on `A` and `L₂`
  on `B`, `∑_i L₁(α_i) L₂(β_i) = ∑_j L₁(α'_j) L₂(β'_j)`. Fixing `y` and applying `L₁` gives an
  identity of functions of `y` in `B`, to which `L₂` is applied.

These are elementary facts proved directly; no literature result is formalized.
