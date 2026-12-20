# Étale descent of the regular centralizer

`Langlands.Ngo.twistedCentralizerStructure` proves
`TwistedCentralizerStructureStatement` for a pinned outer twist equipped
with a `ToralTwist.KostantPair` over a scheme over a field in good
characteristic.

For a parameter \(x\) over a framed test scheme, the section in that
frame is the image of the split Kostant value \(\epsilon(x)\).
`ToralTwist.KostantPair.sectionGroupIso` applies
`TwistedGroup.centralizerIso` to this Lie point. Comparing successive
pullbacks with the pullback by the composite on both sides identifies
the result with an isomorphism between the two pullbacks of \(J\).

The split section group is smooth and commutative by
`regularCentralizerComparison`. It is affine because the Lie scheme is
separated and its stabilizer at the section embeds as a closed subgroup
of a pullback of the affine ambient group. All three properties pass
to pullbacks and across group scheme isomorphisms.

Pull an étale cover carrying frames back to the twisted characteristic
base. In each chart the tautological parameter has a split coordinate
because `splitBaseFrame` is bijective. The isomorphism above supplies
all three properties there. Étale descent for affine morphisms, smooth
morphisms and commutativity of group objects gives the result.
