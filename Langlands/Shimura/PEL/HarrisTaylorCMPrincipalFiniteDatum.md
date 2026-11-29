# Ordinary polarized finite data at a principal Harris level

Fix the original Harris signature and arithmetic data, a connected
admissible base with an algebraically closed point, and the named tensor,
Picard, Weil transition, adelic and finite étale torsion hypotheses. Let `m`
be positive, and assume that the transported subgroup of the original level
is exactly the integral principal congruence subgroup at `m`. Take a degree
index `d` with `HarrisPrimitiveOrdinaryDegreeUniform`.

`tateNormalizedCMPrincipalFiniteDatum` sends an actual
`TateNormalizedCMRepresentative` to a `PolarizedFiniteLevel.Datum` on the
same abelian scheme and with its chosen dual. Its dimension is the
prescribed `Module.finrank ℚ E * n ^ 2` from the original condition.
Its polarization is four times the primitive homomorphism selected by
`tateNormalizedCMPrimitiveRepresentative`. The theorem
`primitivePolarization_four_isPolarization` supplies the polarization
condition, and the uniform degree property gives native degree `d ^ 2`.
The ordered torsion sections come from `harrisPrincipalFullLevelEquiv`
applied to the original invariant normalized orbit.
`tateNormalizedCMPrincipalFiniteDatum_marking` records the geometric
lift condition of the resulting ordinary marking.

`tateNormalizedCMPrincipalRepresentativeOfMarking` uses the inverse of
`harrisPrincipalFullLevelEquiv` to reconstruct the original invariant
orbit from a compatible ordered marking. It retains the actual polarized
action, determinant and dimension, and integral restriction.
`tateNormalizedCMPrincipalFiniteDatum_ofMarking_level` recovers the
literal marking by the inverse law of that equivalence.

`tateNormalizedCMPrincipalFiniteDatum_isomorphic_iff` compares the original
ordinary relation with marked polarized isomorphisms equivariant for the
original integral order. In the forward direction the original
cross-multiple equation identifies the primitive homomorphisms.
`harrisIntegralFrameReduction_apply_iso` identifies the reduction at `m`
of the transported frame, and restriction to the geometric point detects
equality of the ordered global torsion sections.
In the reverse direction, cancellation of four recovers the primitive
polarization equation and hence the cross-multiple equation for the
original polarization. `harrisIntegralFrameCondition_iff_of_tateMap`
identifies the full integral Tate images under the actual isomorphism.
The transported orbit therefore contains a normalized frame.
Its ordered sections agree with those of the target, so injectivity of
`harrisPrincipalFullLevelEquiv` identifies the original level orbits.

`tateNormalizedCMPrincipalFiniteDatum_polarization_eq` applies when the
original polarization already has the ordinary square degree. Write the
original map as `k • μ` for a positive integer `k`. On the geometric
fibre, compose that map with multiplication by four and compose
`4 • μ` with multiplication by `k`. The composites coincide and their
native ranks are respectively `4^(2*g) * d^2` and `k^(2*g) * d^2`.
Characteristic zero gives the multiplication ranks, and `g > 0` and
`d > 0` imply `k = 4`.

`tateNormalizedCMPrincipalFiniteDatumPointIso` compares the actual marked
data before and after changing the geometric point. It uses uniqueness of
the primitive homomorphism and the point-transport equality of ordered
global markings.

For a morphism of connected admissible bases, choose the geometric point
on the source and its composite on the target.
`tateNormalizedCMPrincipalFiniteDatumPullbackIso` compares the ordinary
datum constructed from `tateNormalizedCMRepresentativeBaseChange` with
the ordinary pullback of the original datum. It uses the prescribed
duality naturality and polarization stability. The canonical dual pullback
preserves the primitive homomorphism by
`DualWitness.pullbackPrimitiveRepresentative` and
`harrisPrimitivePolarization_unique`. Additivity gives the same comparison
after quadrupling. The full-level equality comes from
`harrisPrincipalFullLevelEquiv_baseChange`. The isomorphism is the identity
on the pulled-back abelian scheme, with these polarization and ordered
section equalities. `Datum.pullbackWithIso` compares the resulting dual
presentation with the chosen presentation of ordinary pullback.
