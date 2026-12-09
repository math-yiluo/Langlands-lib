# The Weyl integration formula on the elliptic set

Module `Langlands.Representation.RealReductive.UnitaryCartan.EllipticWeylFormula`.

## Setting

`G = productUnitaryGroup ι n p` is the product over `i : ι` of the unitary groups
`U(r_i, n − r_i)` with `r_i = min(p_i, n)`. `χ = charpolyCoeffs ι n p` sends `g` to the family of
coefficients of the characteristic polynomials of its factors. For angles
`θ : TorusAngles ι n = (ι × Fin n → ℝ)`, `t_θ = torusPoint ι n p θ` is the diagonal torus point with
entries `e^{iθ(i,a)}` and `V(θ) = vandermonde ι n θ = ∏_i ∏_{a<b} (e^{iθ(i,a)} − e^{iθ(i,b)})`. The
period box is `unitaryAngleBox ι n = [0, 2π)^{ι × Fin n}` with Lebesgue measure, the Weyl group is
`W = UnitaryWeylGroup ι n = ι → Perm (Fin n)`, acting on angles by
`permuteUnitaryAngles w θ (i, a) = θ(i, w_i a)`, and
`SO(θ) = torusStableOrbital p μG c f θ` is the stable orbital integral on the diagonal torus
(module `UnitaryCartan.TorusIntegration`). A point `g` is elliptic (`IsEllipticPoint`) when all
eigenvalues of its factors have absolute value `1`, and regular (`IsRegularPoint`) when every
factor has `n` distinct eigenvalues. `singularCoeffs ι n` is the closed set of coefficient
families one of whose monic polynomials has a repeated root (module
`UnitaryCartan.EllipticRestriction`).

Both formulas assume statement (i), `UnitaryRegularStableClassMeasuresStatement ι n p` (module
`UnitaryCartan.StableClassExistence`): for every Haar measure `μG`, `c > 0` and regular `γ`,
stable class measures `StableClassMeasures ι n p μG γ c` exist.

## Definition

- `torusWeylIntegrand μG c f Θ θ = Θ(χ(t_θ)) ‖V(θ)‖² SO(θ)` with `SO = torusStableOrbital p μG c f`:
  the integrand of the Weyl integration formula on the period box. Below, `Φ_Θ` denotes this function.

## Main results

- `exists_nhds_ellipticWeylFormula hexist μG hc hθ₀` (**the formula near a regular elliptic
  point**): let `μG` be a Haar measure, `0 < c` and `V(θ₀) ≠ 0`. There is a neighbourhood `N` of
  `χ(t_{θ₀})` such that
  1. every `g ∈ G` with `χ(g) ∈ N` is regular and elliptic, and
  2. for every continuous `φ` on coefficient families with `φ = 0` off `N` and every test function
     `f`, the function `Φ_φ = torusWeylIntegrand μG c f φ`, `θ ↦ φ(χ(t_θ)) ‖V(θ)‖² SO(θ)`, is integrable on
     the period box and
     `∫_G f(g) φ(χ(g)) dμG(g) = (c / |W|) ∫_{[0,2π)^{ι × Fin n}} φ(χ(t_θ)) ‖V(θ)‖² SO(θ) dθ`.
- `ellipticWeylFormula hexist μG hc hΘ hΘs hf` (**the formula on the elliptic set**): let `μG` be a
  Haar measure, `0 < c`, `f` a test function, and `Θ` a continuous function on coefficient families
  whose topological support is disjoint from `singularCoeffs ι n`. Then
  `Φ_Θ = torusWeylIntegrand μG c f Θ`, `θ ↦ Θ(χ(t_θ)) ‖V(θ)‖² SO(θ)`, is integrable on the period box and
  `∫_{G_ell} f(g) Θ(χ(g)) dμG(g) = (c / |W|) ∫_{[0,2π)^{ι × Fin n}} Θ(χ(t_θ)) ‖V(θ)‖² SO(θ) dθ`,
  where `G_ell = {g | IsEllipticPoint ι n p g}`.

These are the Weyl integration formula for the elliptic part of `G`: every regular elliptic stable
class meets the regular part of the compact diagonal torus in exactly one `W`-orbit, and the
Jacobian is `|V(θ)|²`. For the compact group `∏_i U(n)` this is Weyl's integration formula for
compact Lie groups. The form proved here, with stable orbital integrals and the full Weyl group `W`
of the diagonal torus, is derived in the Library. The local group-to-centralizer identity with a
coefficient cutoff is `unitaryStableWeylIntegration_slice` (module
`UnitaryCartan.StableWeylIntegrationProof`). The sum over a stable class and the factor `|W|` come
from that identity and from the symmetrization over the torus angles below. The stable orbital
integral at a regular point follows Shelstad's definition of the stable orbital integral as a sum of
ordinary orbital integrals over the conjugacy classes in a stable class (Shelstad 1983,
Definition 2.4.2, p. 2.5).

## Auxiliary results

- `norm_unitaryWeylSign w`: `‖unitaryWeylSign w‖ = 1`.
- `eq_of_permuteUnitaryAngles_eq hθ h`: if `V(θ) ≠ 0` and `wθ = w'θ`, then `w = w'`, since the
  entries `e^{iθ(i,a)}` of each block are distinct (`unitaryVandermonde_ne_zero_iff`).
- `exists_mem_unitaryAngleBox_torusPoint_eq θ`: every torus point is `t_ψ` for some `ψ` in the
  period box.
- `continuous_charpolyCoeffs_torusPoint`: `θ ↦ χ(t_θ)` is continuous (it factors through the
  classes of the angles modulo `2π` and the continuous circle coordinates `torusCoordinates`).
- `isCompact_range_charpolyCoeffs_torusPoint`: the set `T = {χ(t_θ)}` is compact, being the image
  of the compact box `[0, 2π]^{ι × Fin n}` by the previous two items.
- `charpolyCoeffs_mem_range_torusPoint hreg hell`: for regular elliptic `g`, `χ(g) ∈ T`, because
  `g` is conjugate to a torus point (`exists_isConj_torusPoint`).

## Proof of `exists_nhds_ellipticWeylFormula`

Let `γ₀ = t_{θ₀}`, which is regular. Statement (i) gives stable class measures at `γ₀`, hence orbit
measures `M₀` of density `c` at `γ₀` (`StableClassMeasures.nonempty_orbit`). The local stable Weyl
integration formula with slice properties, `unitaryStableWeylIntegration_slice` (module
`UnitaryCartan.StableWeylIntegrationProof`), gives a neighbourhood `N` of `χ(γ₀)` and an open set
`U` of regular points in the centralizer of `γ₀` (the diagonal torus) such that points of `U` with
equal characteristic polynomials are equal, every `g` with `χ(g) ∈ N` is stably conjugate to a
point of `U`, and, for the stable class measures `S_u` at `u ∈ U` chosen by statement (i), the
function `F(u) = φ(χ(u)) J(γ₀, u) SO_{S_u}(f)` on `U` (extended by `0`) is integrable for
`M₀.centralizer` and `∫_G f · (φ ∘ χ) dμG = ∫_U F dM₀.centralizer`; here
`J = unitaryWeylJacobian`.

1. *Regular and elliptic.* If `χ(g) ∈ N`, then `g` is stably conjugate to some `v ∈ U`; `v` is
   regular, and `v = t_ψ` for some `ψ` (the circle coordinates are surjective,
   `torusCoordinates_surjective`), so `g` is regular and has the characteristic polynomials of
   `t_ψ`, whose roots `e^{iψ(i,a)}` have absolute value `1`.
2. *Angle coordinates.* Write `u_θ` for `t_θ` viewed in the centralizer of `γ₀` and
   `Ũ = {θ | u_θ ∈ U}`. For `θ ∈ Ũ`, `t_θ` is regular, `J(γ₀, t_θ) = ‖V(θ)‖²`
   (`unitaryWeylJacobian_torusPoint`, module `UnitaryCartan.TorusJacobian`) and
   `SO_{S_{u_θ}}(f) = SO(θ)` (`torusStableOrbital_eq`). Hence `F(u_θ) = 1_Ũ(θ) Φ(θ)` for all `θ`,
   with `Φ(θ) = φ(χ(t_θ)) ‖V(θ)‖² SO(θ)`.
3. *Integration in angle coordinates.* By
   `OrbitMeasures.integral_centralizer_eq_setIntegral_unitaryAngleBox` and
   `OrbitMeasures.integrableOn_unitaryAngleBox_of_integrable` (module `TorusIntegration`),
   `1_Ũ Φ` is integrable on the box and `∫_U F dM₀.centralizer = c ∫_box 1_Ũ Φ`.
4. *Weyl symmetrization.* `Φ` is Weyl invariant: `χ(t_{wθ}) = χ(t_θ)` because `t_{wθ}` and `t_θ` are
   stably conjugate, `‖V(wθ)‖ = ‖V(θ)‖` by `vandermonde_permuteUnitaryAngles` and
   `norm_unitaryWeylSign`, and `SO` is Weyl invariant (`torusStableOrbital_permute`). If `θ` lies in
   the box and `Φ(θ) ≠ 0`, then `χ(t_θ) ∈ N`, so `t_θ` is stably conjugate to some `u_ψ ∈ U`; by
   `isStablyConjugate_torusPoint_iff` there is `w` with `t_{wθ} = t_ψ`, so `wθ ∈ Ũ`. If also
   `w'θ ∈ Ũ`, then `u_{wθ}` and `u_{w'θ}` are points of `U` with the same characteristic
   polynomials, hence equal; `wθ` and `w'θ` lie in the box, so
   `eq_of_torusPoint_eq_of_mem_unitaryAngleBox` gives `wθ = w'θ`, and `w = w'` by
   `eq_of_permuteUnitaryAngles_eq` (`θ` is regular because `t_θ` is stably conjugate to a regular
   point). Thus exactly one Weyl translate of `θ` lies in `Ũ`, and
   `integrableOn_and_setIntegral_eq_card_mul` (module `TorusIntegration`) gives the integrability
   of `Φ` on the box and `∫_box Φ = |W| ∫_box 1_Ũ Φ`.

Combining, `∫_G f · (φ ∘ χ) dμG = c ∫_box 1_Ũ Φ = (c / |W|) ∫_box Φ`.

## Proof of `ellipticWeylFormula`

Let `K = T ∩ tsupport Θ`, which is compact. Every `z ∈ K` is `χ(t_θ)` for a regular `t_θ`
(`z ∉ singularCoeffs`, `charpolyCoeffs_mem_singularCoeffs_iff`), so
`exists_nhds_ellipticWeylFormula` applies at `θ` and gives a neighbourhood `N_z`. Finitely many
interiors `int N_{z_i}` cover `K`, and `PartitionOfUnity.exists_isSubordinate` gives continuous
`ρ_i ≥ 0` with `tsupport ρ_i ⊆ int N_{z_i}` and `∑_i ρ_i = 1` on `K`. Put `φ_i = Θ ρ_i`, which is
continuous and vanishes off `N_{z_i}`. For `z ∈ T`, `Θ(z) = ∑_i φ_i(z)` (both sides vanish when
`Θ(z) = 0`, and otherwise `z ∈ K`).

- *Torus side.* Since `χ(t_θ) ∈ T`, `Θ(χ(t_θ)) ‖V(θ)‖² SO(θ) = ∑_i φ_i(χ(t_θ)) ‖V(θ)‖² SO(θ)`;
  each summand is integrable on the box by the local formula, which gives the integrability claim.
- *Group side.* For elliptic `g` with `Θ(χ(g)) ≠ 0`, `g` is regular (as above) and
  `χ(g) ∈ T` (`charpolyCoeffs_mem_range_torusPoint`), so `f(g) Θ(χ(g)) = ∑_i f(g) φ_i(χ(g))` on
  `G_ell`, a measurable set (the preimage of the closed set `ellipticCoeffs ι n`). Each
  `f · (φ_i ∘ χ)` is continuous with compact support, hence integrable, and vanishes off `G_ell`:
  if `φ_i(χ(g)) ≠ 0` then `χ(g) ∈ N_{z_i}`, so `g` is elliptic. Therefore
  `∫_{G_ell} f · (Θ ∘ χ) = ∑_i ∫_G f · (φ_i ∘ χ) = ∑_i (c / |W|) ∫_box φ_i(χ(t_θ)) ‖V(θ)‖² SO(θ) dθ`,
  and summing under the integral gives the formula.
