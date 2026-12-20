# Proof for the geometric local Picard functor

`Langlands.Ngo.Local.geometricPicard` proves
[`GeometricPicardStatement`](GeometricPicard.md) for a generically regular
semisimple disc parameter over an algebraically closed field, under the
pinning and good characteristic hypotheses of the statement. The component
calculation follows Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§3.9, pp. 49–53.

## The pullback and its Picard functor

The proof uses `regularCentralizerComparison` for smoothness and commutativity. The normalized comparison comes from `cameralComparison`, and `cameralFactorization` factors it through an isomorphism with the root functor. Affineness follows from affineness of the regular centralizer over the affine toral base.

The coordinate map of the disc parameter has nonzero discriminant by `discArc_regular` and `discArc_discriminant`. Apply `cameralComponents` to the based datum of the pinning and the factored comparison. The pullback map of the arc is the original scheme morphism by `discCoordinates_spec`. Rewriting along this equality identifies the two group schemes, and `picard_congr` transfers the equality to the Picard functors.

## Components at a cameral lift

For each lift, `cameralComponents` supplies a free transitive Weyl orbit
and the component calculation on a branch of the normalized cover.
The orbit gives the hypotheses for `arithmeticMonodromy`, which recovers
the unique action on the root datum for a compatible action on the arc.

To identify the boundary, apply `arcCentre` with `kostantCentralizerComponents` to the composite of the factorization with the inclusion. This composite is the normalized comparison by construction. The resulting constant sections cover the special fibre components and their generic values have the required Weil formula.

The proof passes the component calculation and these two properties of
the sections to [`cameralDuals`](CameralDualsProof.md) at the same lift.
Writing $H$ for the pullback, the connected Néron quotient identifies
$\pi_0(P(H^0))$ with the cocharacter coinvariants under inertia. The
boundary image in this group equals the image of the centre, so dividing
by it gives $\pi_0(P(H))$. Dually the first group gives the inertia-fixed
subgroup of the dual torus and the second gives the kernel of restriction
to the centre components. The same branch supplies the change of lift and
arithmetic compatibilities in `HasPicardTransport`.
