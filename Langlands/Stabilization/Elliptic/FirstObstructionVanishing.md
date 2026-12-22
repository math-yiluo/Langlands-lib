# A rational point in the derived adelic orbit gives the trivial first obstruction

This module proves one direction of the vanishing criterion in
`Langlands.Stabilization.Elliptic.FirstObstructionStatement` (Kottwitz 1986, §6.3): if some
`a ∈ D(𝔸)` conjugates `γA` to a rational point `x ∈ G(F)` (`MeetsByDerived γA`), then
`HasFirstClass γA 1`. Notation is that of the module `FirstObstructionCocycle`
(`K = F̄`, `B = F̄ ⊗ 𝔸`, `d : D → G` the derived group, `ψ(γ₀)` the geometric point).

- `affineMap_extendSection`, `affinePointMap_extendSection`: extending the coefficients of a
  rational point gives the rational point over the new coefficients; both sides are the
  composite of the structure morphism with the section, by uniqueness of maps to the terminal
  object.
- `derivedImage_extend`: `d` commutes with extending adelic points to `B`.
- `isConj_extendSection_geometricPoint`: if `γA` lies in the class of `ψ(γ₀)` over `𝔸 ⊗ F̄` and
  is conjugate in `G(𝔸)` to the rational point `x`, then `x` and `ψ(γ₀)` are conjugate in
  `G(F̄)`. Both have the same class over `𝔸 ⊗ F̄` (the images of `x` over `𝔸` and over `F̄`
  agree there), and extension of coefficients from the algebraically closed field `F̄` to the
  nonzero ring `𝔸 ⊗ F̄` is injective on conjugacy classes
  (`conjClassesMap_injective_of_isAlgClosed`, for `G` locally of finite type).
- `exists_derived_conj`: a point `y ∈ G(F̄)` conjugate to `ψ(γ₀)` is conjugated to `ψ(γ₀)` by
  the image of a point `k ∈ D(F̄)`. Write `ψ⁻¹(c)`, for a conjugator `c`, as `t · w` with `t`
  in the maximal torus `T₁` and `w` in the derived group of `G₀` (`exists_torus_mul_derived`);
  `ψ(w)` is `d(k)` for some `k ∈ D(F̄)` (`exists_derived_iff`), and `ψ(t)` centralizes `ψ(γ₀)`
  (`commute_geometricPoint_iff_closure`), so `d(k) = ψ(t)⁻¹ c` still conjugates `y` to `ψ(γ₀)`.
- `hasFirstClass_one_of_meetsByDerived`: the direction itself. With `k` from the previous items
  applied to `x`, put `g = diag(k) · a ∈ D(B)`. Then `d(g) γA d(g)⁻¹ = diag(d(k) x d(k)⁻¹) =
  diag(ψ(γ₀))`. For a discrepancy `h_σ`, `a` is fixed by `σ`, so
  `g σ(g)⁻¹ h_σ = diag(v)` with `v = k σ(k)⁻¹ h_σ ∈ D(F̄)`. Since `x` is rational,
  `σ(d(k)) x σ(d(k))⁻¹ = σ(ψ(γ₀)) = d(h_σ) ψ(γ₀) d(h_σ)⁻¹`, from which `d(v)` centralizes
  `ψ(γ₀)`; `exists_transport_geometricDiagonal` gives `s ∈ T(F̄)` with
  `transport(diag s) = d(diag v)`. Taking `t_σ = diag(s)`, whose image in
  `T(B)/T(F̄)` is `1`, the constant cocycle `1` and its class `1` witness `HasFirstClass γA 1`.
