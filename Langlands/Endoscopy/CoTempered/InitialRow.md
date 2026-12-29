# Initial branch on the bounded power row

`InitialRowStatement` is a derived construction of `InitialDirect.AtRow`.
The length-one sign calculation in AGIKMS (arXiv:2410.13504v3), Lemma
7.2.2(3), printed pp. 123–124, and the initial case in §7.3 motivate this
step. The conclusion supplies the row used by the scalar induction. It
remains conditional on the models described below.

## Assignment and labels

Take the degree cut at `G` of a local system with the component induction
conclusions below `G` and the early steps at its degree. On the cut assume
bounded tempered pairings, a tensor catalog, packet coordinates, ordinary
determinants, standard range, a trivial split degree-zero endpoint,
second countability of the table groups, `TableAdmissible` and the family
and degree constraint `StandardLevi` on the standard modules. Use the
presentation counts, pair multiplicity, cuspidal slice, product quotient
and tensor label statements. The representation universe is
`max (g+1) (u+1) j r`, where `g` is the group universe, `u` the field
universe and `j` indexes the component data.

Fix a marked case for a common field, a labeled power row `H` for the
Aubert family `U` and parabolics `P` at the inducing representation.
A line is used if its length-one block occurs in the table, or if it is
the marked good-type class of odd Arthur length with that block absent
from the inducing parameter. The isolated lines are the initial gaps and
the analogous marked class with every length absent.

## Models on the original table

Use the canonical topology of the extension in the factors and a local
base field acting on it. Fix a bicontinuous involutive algebra automorphism,
Borel structures on the GL groups and products, GL Haar measures, an
embedding of the labels into unitary cuspidal data and the component
indices and Aubert models realizing `U.J`. For the Jacquet datum `J`
require the Weil dimensions as ranks, positive ranks and uniqueness up to
isomorphism of attachments at those ranks, the attached segment twists,
actual counts for `H.T.jac` and a Levi match with `P`. The induction tower
has cap `G.degree` and actual length-one induction counts on the used lines.
Require standard modules at the inverse images of the table occurrences
and the bounded segment comparisons for every present block of length at
least two.

`InitialRow.Models` requires the discrete parabolic comparisons, the
absent-block models at reduced occurrences, and the transfer models for
eligible used lines or present classes at discrete occurrences when the
length-one multiplicity is below two. It also requires the induction and
Jacquet geometry `InitialGeometry.Parabolics`, the type and one-factor
charts at every tempered position of a used length-one label and the
split-plane comparison `InitialPairPackets.Binary`. The isolated-column
hypothesis concerns discrete sources with the class absent, eligible and
within the degree bound for raising. It includes the full orthogonal case.

## Reflected word

Reflect the GL models using `dualAction` and transport the operators by the
row permutation. Assume `InitialAction.Entries`, which includes the two
multiplicity comparisons at disconnected entries, and compatibility of
attachments with the dual Weil traces. Require `InitialMoves.Inputs` on
the reflected models.

Take reduced occurrences `x,y`, with the length-one block present at `x`
and of multiplicity at most one at `y`. For `m+n > 0` suppose the transported
zero-exponent power of order `m+1` vanishes on the inverse image of `x`,
the ascent coefficient at the inverse image of `y` is nonzero, and the
Levi route of length `m+n` exists. Require a segment label with singleton
Weil constituent the specified basis element and `InitialWord.Models`
there. These are comparisons of representations, including the flag,
transpositions, induction in stages and packed end with iterated zero
suffix.

The conclusion gives the local data, actual negative models matching `P`
and a tower with the routes required by `InitialDirect.AtRow` on this
same power row.
