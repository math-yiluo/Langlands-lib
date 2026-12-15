# Restriction of entire induced traces to a fixed split character

`inducedTraceSplitTransfer` deduces the covariant assertion of
`InducedTraceHolomorphyStatement` from its ordinary assertion for the same
parabolic pair and inducing representation. This is the split central
specialization of the compact picture in Knapp, *Representation Theory of
Semisimple Groups* (1986), §VII.1, pp. 168–169, especially (7.2) and (7.3a),
and Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les groupes
de Lie réductifs. II* (1990), §1.3, p. 198. The transfer argument uses the
Library's `splitAverageTrace` and the product decomposition of the group
as in Wallach, *Real Reductive Groups I* (1988), §2.2.2, pp. 48–49.

For an inner-type group, `ParabolicPair.hasSplitCharacter_affine` applies
`normalizedInductionRep_exp_lieSplitComponent` to each split central
element `exp H`. Its scalar is `exp ((ν₀ + η)(H))`, where the central
split Lie algebra is included in the split part of the parabolic. The
condition on `η` kills its contribution. The hypothesis on `ν₀` therefore
gives `χ(exp H)⁻¹` throughout the affine family.

The homeomorphism `⁰G × A_G ≃ G` and the open projection to `A_G` give
local compactness for choosing a Haar measure on `A_G`. Combine it with
the given measure on `⁰G` using `splitProductMeasure`. The Borel structure
on the top subgroup equals the induced one, and pulling the product Haar
measure back along the open inclusion gives a Haar measure there.

By surjectivity of split averaging, choose a single smooth compactly
supported lift `F` of the covariant test. If `t` is its ordinary trace
function for this Haar measure, the required function is `η ↦ t (ν₀ + η)`.
It is complex differentiable by composition with the affine inclusion.
At each exponent, the split character proved above permits the trace
equivalence in `splitAverageTrace`, transferring the full `HasTraceOn`
witness to the given zero-group measure. The lift and the argument apply
to all smooth covariant tests without a compact-type finiteness assumption.
