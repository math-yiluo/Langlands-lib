# Rational points of a stabilizer fibre

Let a group scheme $G$ over $S$ act on $Z$ over $S$. Fix a test
$f\colon \operatorname{Spec}R\to S$ and a point $x$ of $Z$ over $f$.
`ActionStabilizer.actionAt` uses `baseChangeBasePointsEquiv` to let
$G_f(R)$ act on the set of such points by the original scheme action.
It is a specified action, so different actions of the same group on the
same scheme can be used separately.

`mem_range_at` identifies the image on $R$-points of the inclusion of the
stabilizer fibre with the elements fixing $x$. It applies
`mem_range_fibreInclusion_iff` to the identity test, then uses naturality
along the identification of this test over $S$ with $f$.

For $Z$ separated over $S$, let $j$ be an isomorphism from a group scheme
$J$ over the test to the stabilizer fibre. The composite of $j$ with the
fibre inclusion is a closed subgroup representing the same image functor.
`fibreStabilizerEquiv` applies the equivalence on points of this representative
and the preceding calculation. Its projection to $G_f(R)$ is exactly the
map on points of that composite.

For affine $J$ and $G_f$ and a topology on $R$,
`fibreStabilizerHomeomorph` gives the multiplicative homeomorphism from
$J(R)$ with the affine point topology to the stabilizer with the subspace
topology. The projection is inducing by `isEmbedding_rationalPointMap`
for the closed immersion, so the bijection onto this subgroup is inducing
as well. Over a Hausdorff ring `isClosed_stabilizer_at` gives closedness
using `isClosed_rationalPoint_subgroup` on the fibre itself.

This construction derives from the functor of points of a stabilizer and
its closed immersion. One application is the identification $J_a=I_γ$
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.4.3 and
1.6.2. For a section $ε$ evaluated at a parameter $a$, the comparison
of iterated pullbacks used in `ActionStabilizer.sectionGroupInclusion`
gives $j$ from the pullback of the section group to the fibre at $a ≫ ε$.
The result also applies after composing with a chosen torus model of this
pullback. It does not construct the torus model.
