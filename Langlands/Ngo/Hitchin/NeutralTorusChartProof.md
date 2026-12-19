# Transport of the regular torus chart to the neutral subgroup

`Langlands.Ngo.Hitchin.neutralTorusChart` proves
[`NeutralTorusChartStatement`](NeutralTorusChart.md). The two groups use
exactly the same regular frames. The proof uses the given relative
identity component and the given chart of the full group.

## Sections over the regular open

Let $i:J'\to J$ represent the relative identity component. Since $i$ is
an open immersion, it is a monomorphism. Thus two sections on a test
scheme $V$ that agree after composition with $i$ are equal.

To lift a section $g$ of $J$, `bijective_neutral_sections` applies
`IsRelativeIdentityComponent.factors_iff`. For each base point $s$, every
point in the image of $g_s$ must belong to the identity component of
$J_s$. Such an image point has a preimage in $V_s$. The homeomorphism
`Scheme.Hom.fiberHomeo` sends that preimage to a point of $V$ lying over
$s$, so $s$ lies in the regular open. This argument also covers empty
fibres, where there are no image points to check.

For such an $s$, `connectedFiber_of_mem` lifts the residue field point
through the open immersion. Cancelling the pullback square of the
restriction from the square defining the fibre exhibits $J_s$ as a
field pullback of the restricted group. Geometric connectedness on the
open therefore makes $J_s$ connected. Its identity component is the
whole fibre, proving the criterion. This direct use of the supplied
representative needs no further application of smoothness.

## Transport and uniqueness

The group-valued Yoneda functor gives the homomorphism on sections
induced by $i$. `MulEquiv.ofBijective` makes it a multiplicative
equivalence on every framed test, since the frame certifies that the test
maps into the regular open. Compose this equivalence with $H.ev\ E$ for
each frame $E$. The resulting evaluation sends $g'$ to the value of $H$
on $i\circ g'$, which gives `CompatibleTorusCharts` by definition.

Restriction along a test morphism commutes with composition by $i$ by
associativity. The character values therefore satisfy the naturality law
of $H$. Finally, compatibility determines the evaluation at every test,
frame and section. Extensionality of multiplicative equivalences and
functions gives equality of the evaluation fields, and proof irrelevance
identifies the naturality proofs.
