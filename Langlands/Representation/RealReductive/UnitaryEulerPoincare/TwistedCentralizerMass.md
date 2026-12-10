# Mass of the twisted centralizer at a point with regular elliptic norm

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.TwistedCentralizerMass`
proves that a Haar measure of trace-form density `c` on the twisted centralizer
`I_δ = {x | x⁻¹ δ θ(x) = δ}` of a point `δ` of `GL_n(ℂ)` with regular elliptic norm `N δ` has total
mass `c (2π)^n`, with `c > 0`. Here `θ(g) = σ(g)⁻¹` for `σ(X) = J X* J`.

## Results

- `commute_of_commute_regular`: two matrices commuting with a regular unit commute with each other.
- `commute_of_twistedNorm`, `commute_twistedNorm_of_mem`: a unit whose twisted norm is a unitary
  point `t` commutes with `t`, and an element of the twisted centralizer of `δ₀` commutes with
  `N δ₀`.
- `mem_twistedCentralizer_iff`: if `N δ₀ = t` is a regular point of the unitary group, the twisted
  centralizer of `δ₀` is the centralizer of `t` in the unitary group. An element `x` of the twisted
  centralizer commutes with `t`, hence with `δ₀`, and then `x⁻¹ δ₀ θ(x) = δ₀` gives `θ(x) = x`.
- `twistedCentralizerEquiv`: the resulting identification, the identity on matrices.
- `twistedCentralizerLie_eq`: the twisted centralizer Lie algebra `twistedCentralizerLie σ δ₀` is
  the centralizer Lie algebra of `t` in the unitary group.
- `twistLinear_unitsConj`, `map_twistedCentralizerLie`, `twistedCentralizer_conj`: twisted
  conjugation `δ ↦ y⁻¹ δ θ(y)` carries the twisted centralizer and its Lie algebra at `δ` to those at
  the conjugate point, and transports Haar measures with trace density without changing the mass.
- `twisted_centralizer_mass σ hσ δ hr he μ hμ`: for `N δ` regular and elliptic and a Haar measure `μ`
  on the twisted centralizer with trace density `c`, `(μ univ).toReal = c (2π)^n` and `0 < c`.

## Proof of `twisted_centralizer_mass`

By `exists_isConj_unitary` (module `EllipticPoints`), `N δ` is conjugate to a point `t` of
`U(p, q)`, `t = y N δ y⁻¹`, which is again regular and elliptic. The twisted conjugate
`δ₀ = y δ θ(y)⁻¹` has norm `N δ₀ = y N δ y⁻¹ = t` (`AlgebraInvolution.twistedNorm_twistedConj`).
Twisted conjugation transports `μ` to a Haar measure of the same density and the same total mass
on the twisted centralizer of `δ₀` (`twistedCentralizer_conj`). By `mem_twistedCentralizer_iff` and
`twistedCentralizerLie_eq` that group, with its Lie algebra, is the centralizer of `t` in
`U(p, q)`; the identification `twistedCentralizerEquiv` is the identity on matrices, so it
preserves the trace density (`hasTraceDensity_map_unitsConj` with the unit `1`). The mass is then
`unitary_centralizer_mass` (module `CentralizerMass`).

## Sources

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991), printed p. 124: the twisted centralizer of a `θ`-regular point
is canonically isomorphic to the centralizer of its norm; printed p. 125: at an elliptic norm it is
the elliptic torus. Here the isomorphism is proved for norms in `U(p, q)` and transported to the
general case by twisted conjugation.
