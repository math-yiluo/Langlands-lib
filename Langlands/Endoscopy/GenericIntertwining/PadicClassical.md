# The p-adic left cocycle for classical Tits lifts

This is a conditional form of Lemma A.6.1 in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Appendix A.6, pp. 151–156. It applies to an actual `ClassicalTits.Correction`
for three lifts of Levi subgroups, with the transported parabolics and
normalized smooth induction of `LiftProduct.LeftCocycle`. The scalar part
uses a common-closure local-constant system, a nontrivial additive character,
self-dual measures, a geometric Frobenius and a reciprocity lift $w$ of $-1$.
The local base field is `E.field`.

Assume a diagram of one of the three classical forms and the weight and
orbit-sum paths `ClassicalWeight.Realizes` and `ClassicalFold.Realizes`
for the same signed transformations $a,b$. The diagram data `Splitting`
are split or give a field with index-two Weil subgroup and the continuous
quadratic character $\eta$ cutting it out. In the split case the diagram
action must be trivial. The field datum includes a self-dual measure for
the trace character. Fixed singleton labels use the base field. An
exchanged pair uses the upper field for the special linear rank-one factor.
A triple uses the special unitary rank-one factor of this quadratic tower.

`PadicClassical.Parameter` supplies the Weil–Deligne pairs indexed by dual
weights, their continuity and duality on opposite returning weights. On
those weights it supplies the pinned action in an absolute root basis and
the decomposition at $w$ into a Levi endomorphism and the transported pinned
action. The diagonal of the Levi endomorphism in a triangular basis is
given by a common torus point on the absolute coroots of that weight.
Assume this torus point on the split centre computes the action on the
inducing representation of the cocharacters evaluated at $-1$.

`PadicClassicalStatement` gives the composition of the two left translations
with the canonical transport cast, using the direct lift on the other side.
The three scalars are `first`, `second`, `direct` of `Parameter.factors`.
Each is the product of the epsilon values at $1/2$ divided by the rank-one
lambda product, using the inversion sets of the two paths. The second
factor uses indices pulled back along the first step.

No parity restriction beyond the supplied lifts and paths is imposed in
even orthogonal type. Constructing the paths, lifts and parameter of a
particular classical group and establishing its central character comparison
are separate requirements. The result concerns the left translations in
the normalized operator and does not include the common-Levi intertwiner.
