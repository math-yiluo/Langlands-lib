# Additivity of the compact-support Euler characteristic with finite field coefficients

This module proves that the compact-support Euler characteristic with finite field coefficients,
`torsionCompactEulerCharacteristic` of [`EulerPoincare`](EulerPoincare.md), is additive on short
exact sequences of constructible sheaves. Raynaud's proof of the finite-coefficient
Grothendieck–Ogg–Shafarevich formula uses the additivity of both sides of the formula at the
beginning of the final part of the proof of Théorème 1 (Raynaud 1965, §4, "Fin de la
démonstration du théorème 1", printed p. 136, PDF p. 9), to reduce to sheaves of the form
`i_* A_η` and then to pass to the Grothendieck group of the coefficient modules.

## Statements

- `finrank_range_add_finrank_range_of_exact`: for an exact sequence `A → B → C` of vector spaces
  over a field `Λ` (a `ShortComplex` in `ModuleCat Λ` that is `Exact`) with `B`
  finite-dimensional, `dim im(A → B) + dim im(B → C) = dim B`.
- `finsum_negOnePow_finrank_homology_obj₂`: let `K₁ → K₂ → K₃ → K₁[1]` be a distinguished
  triangle in the derived category of `ModuleCat Λ`, with every `H^n(K_i)` finite-dimensional
  and only finitely many `H^n(K₁)` and `H^n(K₃)` nonzero. Then
  `Σ_n (-1)^n dim H^n(K₂) = Σ_n (-1)^n dim H^n(K₁) + Σ_n (-1)^n dim H^n(K₃)`, the sums being
  `finsum`s over `n : ℤ` (no finiteness of the support for `K₂` is assumed: it follows).
- `torsionCompactEulerCharacteristic_add`: let `k` be a field, `f : Y ⟶ Spec k` locally of finite
  type with a compactification, `Λ` a finite field with `ringChar Λ ≠ ringChar k`, and
  `0 → G₁ → G₂ → G₃ → 0` a short exact sequence of constructible étale sheaves of `Λ`-modules on
  `Y` (a `ShortComplex` that is `ShortExact`). Then
  `χ_c(Y_k̄, G₂) = χ_c(Y_k̄, G₁) + χ_c(Y_k̄, G₃)`.

## Proofs

- `finrank_range_add_finrank_range_of_exact`: rank–nullity for `B → C` and the equality of the
  range of `A → B` with the kernel of `B → C` (`ShortComplex.Exact.moduleCat_range_eq_ker`).
- `finsum_negOnePow_finrank_homology_obj₂`. Write `a_n, b_n, c_n` for the dimensions of
  `H^n(K₁), H^n(K₂), H^n(K₃)`, and `r_n, s_n, t_n` for the ranks of `H^n(K₁) → H^n(K₂)`,
  `H^n(K₂) → H^n(K₃)` and of the connecting map `δ : H^n(K₃) → H^{n+1}(K₁)`. Exactness of the
  long exact homology sequence at `H^n(K₂)`, `H^n(K₃)` and `H^{n+1}(K₁)` (Mathlib's
  `DerivedCategory.HomologySequence.exact₂`, `exact₃`, `exact₁`) and the first statement give
  `b_n = r_n + s_n`, `c_n = s_n + t_n` and `a_n = t_{n-1} + r_n`. Hence `t`, then `b`, have
  finite support, and with `u_n = -(-1)^n t_n`,
  `(-1)^n (b_n - a_n - c_n) = u_n - u_{n-1}`. The sum over `n` of the right side is `0`, since
  `n ↦ n - 1` is a bijection of `ℤ` (`finsum_comp_equiv`).
- `torsionCompactEulerCharacteristic_add`. The pullback `f.geometricFiberProj^*` to the
  geometric fibre is exact, so it carries the sequence to a short exact sequence
  (`ShortComplex.ShortExact.map_of_exact`), whose triangle in the derived category
  (`ShortComplex.ShortExact.singleTriangle`) is distinguished. The compactly supported derived
  global sections `Etale.compactlySupportedGlobalSections` of `Y_k̄ ⟶ Spec k̄` form a triangulated
  functor (weil-conjectures, `Etale.isTriangulated_compactlySupportedGlobalSections`), so the
  image triangle is distinguished, and its `n`-th homology objects are the groups
  `torsionCompactCohomology Λ f G_i n` by definition. Their finiteness and bounded support are
  `finiteDimensional_torsionCompactCohomology` and
  `finite_support_finrank_torsionCompactCohomology` of
  [`TorsionCompactCohomologyFinite`](TorsionCompactCohomologyFinite.md); the second statement
  concludes.

`#print axioms torsionCompactEulerCharacteristic_add` lists only `propext`, `Classical.choice`
and `Quot.sound`.
