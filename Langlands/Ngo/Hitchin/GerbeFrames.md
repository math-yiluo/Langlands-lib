# Relative frames from the gerbe of regular fields

The complement of the exceptional discs in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §4.15, p. 84, is where the prescribed fields
are regular semisimple. This module derives the classification of pairs
there from a regular gerbe presentation as in `Langlands.Ngo.LineGerbe`.

For a group acting on a scheme of fields over a common base,
`DiscProduct.FieldConjugacy` requires any two test points to be
conjugate on smooth neighbourhoods of every point of their test.
`FieldConjugacy.locallyRelated` first takes the fibre product of the two
bundles of a pair of quotient objects. It is fppf and supplies a point
of each bundle. On the smooth neighbourhoods, translate the first point
so that its field agrees with the second one. Taking the coproduct of
the neighbourhoods yields one flat, locally finitely presented,
surjective map carrying both points with equal fields.

For an invariant map $\chi$ with stabilizer evaluation, suppose we have
an `IsGerbePresentation` on $U$ and $\chi^{-1}(rs)\subseteq U$.
Let $i$ map into the family of curves with $a\circ i$ taking values in
$rs$. The `originalField` of a test point in the restricted scheme
of prescribed fields forgets the two base changes. Its characteristic
is the pullback of $a$. Hence the smooth local arrow of the gerbe applies
to two such points. Regard the smooth neighbourhood as a test via its
projection and recover the conjugating element by the two base change
equivalences for group points. Equivariance and injectivity of projection
from the prescribed fibre prove `fieldConjugacy_of_gerbe`.

For an affine structure group and a reference Higgs pair in the fibre,
`HiggsFiber.gerbeFrameEquivalence` now identifies the groupoid of open
pairs with the groupoid of torsors under the restricted centralizer.
It uses the preceding local agreement, the regular action from the
band, and the affineness and smoothness of the band supplied by the
presentation. It applies to arbitrary such restrictions $i$.
