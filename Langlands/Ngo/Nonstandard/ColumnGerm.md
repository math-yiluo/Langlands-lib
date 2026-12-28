# Transporting a local specialization to the ambient scheme

This is a derived change of base for the specialization used in the
support comparison of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Proposition 7.7.4. Its purpose is to use the same ambient coefficient
pairing on the two fibres. The argument refines the comparison on germs
in `CapPullPoint` by retaining the actual lifts of the geometric points.

Let $g:Y\to X$ and $o\in Y$, $x\in X$. Given an isomorphism of the
spectra of the chosen algebraic closures over $X$, `liftEquiv` identifies
lifts of the geometric point at $x$ to each weakly étale $V\to X$ with
lifts at $o$ to $V\times_X Y$. Pair the lift over $X$ with the geometric
point over $Y$. Projection followed by a change back along the inverse
isomorphism gives the inverse operation. The two projections prove
naturality, giving `liftComparison` on the functors of lifts.

For a prime $\ell$, `ComparesLifts` requires a natural isomorphism of
these functors carrying the germ of each section of every coefficient
module to the germ of the pulled section under the given comparison of
module fibres. In `pointIso_lift` we evaluate germs in the field fibres,
using the forgetful comparison as in `CapPullPoint`. The two equalities
`fieldTransport_germ` and `fieldGerm_comp` identify the resulting lift
with the one in `liftComparison`. With Noetherian underlying spaces,
$g(o)=x$ and integral residue field map, `exists_liftComparison` uses the
isomorphism of algebraic closures and the conjugation of automorphisms in
`ColumnPoint` to obtain both `ComparesLifts` and `RespectsResidue` for
the same comparison.

Use such comparisons at two points $o,t$ with images $x,y$. The map
`ambientTransport` passes from the fibre at $x$ to the fibre at $o$,
applies a natural transformation to the fibre at $t$ and returns to the
fibre at $y$. If the transformation transports geometric germs,
`ComparesLifts.transport` constructs a map of site points over $X$ by the
same conjugation on lifts. The two given germ identities and the local
germ identity prove the ambient one. This last construction uses only
the comparisons of lifts and works without a Noetherian assumption.
