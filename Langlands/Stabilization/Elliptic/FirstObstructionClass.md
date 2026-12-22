# Existence and uniqueness of the first obstruction class

This module proves the existence and uniqueness half of
`Langlands.Stabilization.Elliptic.FirstObstructionStatement` (Kottwitz 1986, §6.2): for a
regular elliptic datum `r` and a point `γA ∈ G(𝔸)` whose conjugacy class over `F̄ ⊗ 𝔸` is that
of `ψ(γ₀)`, there is exactly one class `y` in the locally constant cohomology
`TorusAdeleH1 F T` of `Gal(F̄/F)` with values in `T(F̄ ⊗ 𝔸)/T(F̄)` (with `T` the simply connected
torus of the datum) satisfying `r.HasFirstClass γA y`. Notation is that of the module
`FirstObstructionCocycle`.

- `exists_conjugates`: under the hypothesis on `γA`, some `g ∈ D(F̄ ⊗ 𝔸)` satisfies
  `Conjugates γA g`, i.e. `d(g) γA d(g)⁻¹ = diag(ψ(γ₀))`. The hypothesis gives `c ∈ G(𝔸 ⊗ F̄)`
  conjugating the two points; moving it to `F̄ ⊗ 𝔸` by the commutativity isomorphism of the
  tensor product gives `g'`. Write `ψ⁻¹(g') = t · y` with `t` a point of the maximal torus `T₁`
  of `G₀` and `y` a point of its derived group (`exists_torus_mul_derived`); `ψ(y)` is the image
  of a point `g` of `D` (`exists_derived_iff`), and `ψ(t)` centralizes `ψ(γ₀)`
  (`commute_geometricPoint_iff`), so `d(g) = ψ(t)⁻¹ g'` still conjugates `γA` to `diag(ψ(γ₀))`.
- `exists_hasFirstClass`: existence. With `g` from `exists_conjugates` and discrepancies `h_σ`
  (part of the regular elliptic hypothesis), `exists_transport_eq` and `defect_commute` give
  `t_σ ∈ T(F̄ ⊗ 𝔸)` with `transport t_σ = d(g σ(g)⁻¹ h_σ)`. Their images in the quotient by
  diagonal points of `T(F̄)` form a cocycle by `exists_geometricDiagonal_cocycle`. Local
  constancy: `D` is affine of finite type over `F` (a closed subgroup of `G`), so
  `exists_conjugate_eq` gives a finite subextension `E` with `σ(g) = g` for `σ` fixing `E`;
  for such `σ`, `transport t_σ = d(diag h_σ)`, which commutes with `diag(ψ(γ₀))`, so by
  injectivity of the diagonal `d(h_σ)` commutes with `ψ(γ₀)`, and
  `exists_transport_geometricDiagonal` with injectivity of `transport` shows that `t_σ` is
  diagonal, i.e. the cocycle is `1` on the open subgroup fixing `E`
  (`isLocallyConstant_of_eq_one`). The class `lcClass z` of this cocycle witnesses
  `HasFirstClass`.
- `hasFirstClass_unique`: uniqueness. For two witnesses `(g, z)` and `(g', z')`, `d(g' g⁻¹)`
  commutes with `diag(ψ(γ₀))`, so `transport s = d(g' g⁻¹)` for some `s ∈ T(F̄ ⊗ 𝔸)`
  (`exists_transport_eq`); `exists_geometricDiagonal_coboundary` shows that for every `σ`,
  `z'(σ) = s̄ · z(σ) · σ(s̄)⁻¹` in the quotient, which is the cohomology relation defining
  `LocallyConstantH1`; this holds whatever discrepancies were chosen for the two witnesses.
- `existsUnique_hasFirstClass`: the two previous items combined.
