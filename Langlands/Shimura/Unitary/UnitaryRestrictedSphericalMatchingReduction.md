# Restriction of similitude principal series to the unitary group

Module `Langlands.Shimura.Unitary.UnitaryRestrictedSphericalMatchingReduction`, namespaces
`Langlands.Shimura.KottwitzUnramified` (chart computations) and
`Langlands.Shimura.CentralSimpleUnitaryData` (restriction and the reduction theorem).

## Content

Let `D` be a central simple unitary datum over the CM extension `K / E`, `p` a finite place of
`ℚ`, `c : UnramifiedChart D.toSecondKindInvolution p n` a standard unramified chart of the
similitude group `G` at `p` (Library module `Langlands.Shimura.Unitary.KottwitzChart`), with
diagonal torus `T = c.torus` and Borel subgroup `B = c.borel`, and `G₀` the unitary group, with
`ι = D.unitaryLocalInclusion p : G₀(ℚ_p) → G(ℚ_p)`. The module proves:

1. **`G(ℚ_p) = T · G₀(ℚ_p)`** (`exists_torus_mul_unitaryLocalInclusion`): every `g ∈ G(ℚ_p)` is
   `t · ι(x)` with `t ∈ T` and `x ∈ G₀(ℚ_p)`.
2. **Continuity** (`continuous_unitaryLocalInclusion`): `ι` is continuous for the topology of
   `G₀(ℚ_p)` as affine points of `D.rationalUnitaryGroupScheme` and the topology of the
   similitudes `KottwitzUnramified.LocalPoints`.
3. **Restriction** (`restrictPrincipalSeries`, `restrictPrincipalSeries_injective`): for a
   complex character `ξ` of `T`, restricting functions along `ι` is an injective intertwining map
   from the restriction to `G₀(ℚ_p)` of `c.principalSeries ξ` to
   `unitaryPrincipalSeries c (ξ ∘ unitaryTorusInclusion c)`.
4. **Reduction** (`unitaryRestrictedSphericalMatching_of_parameterUniqueness`):
   `UnitarySphericalParameterUniquenessStatement D` implies
   `UnitaryRestrictedSphericalMatchingStatement D`.

It also proves `IsSubquotientOf.of_injective`: a subquotient of a representation `ρ` is a
subquotient of every representation into which `ρ` embeds by an injective intertwining map.

## Proofs

*A torus point with a prescribed multiplier* (`UnramifiedChart.multiplierTorusPoint`). In the
chart, a point `g` with multiplier `ν ∈ ℚ_p^×` has matrix coordinates `g_w ∈ GL_n(K_w)` with
`g θ(g) = ν`, where `θ(x)_w = J · c_w(x_{w̄})ᵀ · J` (`c.involution_eq`). Two facts about the chart
are proved first:

- `UnramifiedChart.conj_completionMap`: `c_w` carries the image of `s ∈ ℚ_p` in `K_{w̄}` to its
  image in `K_w`. The involution fixes the scalar `s ⊗ 1`, whose coordinates are the scalar
  matrices `s`; comparing a diagonal entry of `θ(s) = s` gives the claim.
- `UnramifiedChart.det_transportedInvolution`: `det θ(x)_w = c_w(det x_{w̄})`, because `θ(x)_w`
  is the transpose of `c_w(x_{w̄})` with rows and columns reversed.

Taking determinants in `g θ(g) = ν` gives `det(g_w) · c_w(det g_{w̄}) = ν^n`
(`UnramifiedChart.det_mul_conj_det`). Let `t_w` be the diagonal matrix with entries `ν` at the
positions `k < n - 1 - k`, `1` at the positions `k > n - 1 - k`, and, for odd `n`, the entry
`det(g_w) · ν^{-(n-1)/2}` at the middle position (`torusFactorEntry`, `torusFactorUnit`). Since
`θ(diag(e))_w = diag(k ↦ c_w(e_{w̄}(n - 1 - k)))`
(`UnramifiedChart.transportedInvolution_diagonal`), the entry of `t θ(t)` at position `k` of `w`
is `ν · 1`, `1 · c_w(ν) = ν`, or, at the middle position,
`det(g_w) · c_w(det g_{w̄}) · ν^{-(n-1)} = ν`
(`UnramifiedChart.torusFactorEntry_mul_conj`). So `t θ(t) = ν`
(`UnramifiedChart.torusFactorUnit_similitude`) and `t` is a point of `T` with the multiplier of
`g` (`UnramifiedChart.multiplierTorusPoint_multiplier`). No Iwasawa decomposition is used.

*Proof of 1.* With `t = c.multiplierTorusPoint g`, the point `t⁻¹ g` has multiplier `1`, so it is
`ι(x)` by `mem_range_unitaryLocalInclusion`, and `g = t · ι(x)`.

*Proof of 2.* By `unitaryLocalInclusion_apply`, `ι(x)` is the image of the composite
`x ≫ rationalUnitaryInclusion` under `rationalAffinePointsEquiv`. Composition with a morphism of
schemes is continuous on affine points (`GroupScheme.continuous_affinePointPostcomp`), and the
identification of the affine points of the similitude group scheme with the similitudes is a
homeomorphism (`AlgebraInvolution.SchemeModel.affinePointsContinuousEquiv`).

*Proof of 3.* For `f` in `c.principalSeries ξ`, the function `x ↦ f(ι(x))` on `G₀(ℚ_p)`
(`restrictPrincipalSeriesFunction`):

- is covariant: for `b ∈ unitaryBorel c`, `f(ι(b) ι(y)) = ξ(diagonal part of ι(b)) f(ι(y))`, and
  the diagonal part of `ι(b)` in the chart is the image of the diagonal part of `b` in `G₀(ℚ_p)`
  (`unitaryTorusInclusion_unitaryTorusProjection`, from `unitaryLocalInclusion_torusPart`);
- is invariant under right translation by the open subgroup `ι⁻¹(U)`, where `U` is an open
  subgroup of `G(ℚ_p)` fixing `f`; this uses 2.

Right translation commutes with restriction because `ι` is a homomorphism, so restriction is an
intertwining map. It is injective: if `f₁` and `f₂` agree on `ι(G₀(ℚ_p))`, then by 1 every
`g` is `t · ι(x)` with `t ∈ T ⊆ B`, and `fᵢ(t · ι(x)) = ξ(t) fᵢ(ι(x))`.

*Proof of 4.* Let `τ` satisfy the hypotheses of `UnitaryRestrictedSphericalMatchingStatement`
for characters `ξ` of `T` and `ξ'` of `unitaryTorus c`. By `IsSubquotientOf.of_injective` and 3,
`τ` is a subquotient of `unitaryPrincipalSeries c (ξ ∘ unitaryTorusInclusion c)`, and the
character `ξ ∘ unitaryTorusInclusion c` is unramified because `ξ` is. Applying
`UnitarySphericalParameterUniquenessStatement` to `ξ'` and `ξ ∘ unitaryTorusInclusion c` gives
`unitaryBaseChangeEigenvalues c ξ' w =
unitaryBaseChangeEigenvalues c (ξ ∘ unitaryTorusInclusion c) w`, and the right side is
`c.baseChangeEigenvalues ξ w` by `unitaryBaseChangeEigenvalues_restrict`.

## Origin

The comparison follows Clozel (*Représentations galoisiennes associées aux représentations
automorphes autoduales de `GL(n)`*, Publ. Math. IHÉS 73 (1991), §5.2, pp. 138–140), who compares
the unramified components of a representation of the similitude group and of the unitary group
through restriction from `G(ℚ_p)` to `G₀(ℚ_p)`. The decomposition `G(ℚ_p) = T · G₀(ℚ_p)` through
determinants replaces the argument by the Iwasawa decomposition `G(ℚ_p) = B 𝒦` given in
`UnitaryRestrictedSphericalMatchingStatement.md`.
