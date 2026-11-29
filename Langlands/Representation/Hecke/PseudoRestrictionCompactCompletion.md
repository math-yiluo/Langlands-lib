# Pseudo-restriction as the smooth part of the compact-open completion

The calculation following VI.9.7 in David Renard, *Représentations des
groupes réductifs p-adiques*, French edition dated 9 July 2026, printed
p. 206 (PDF p. 212), identifies pseudo-restriction with the subgroup-smooth
vectors of the compact-open completion. The regular Hecke Hom description
is from I.1.4, printed p. 10 (PDF p. 16). The pseudo-forgetful functor is
defined in I.2.3.2, printed pp. 17–18 (PDF pp. 23–24), and its Hecke
bimodule for a continuous homomorphism is given in III.2.1, printed
p. 70 (PDF p. 76).

`compactCompletionPullbackFunctor` restricts the algebraic action on
compact-open families along the group homomorphism. Its maps act componentwise.
`smoothCompletionPullbackFunctor` takes the smooth part of that action.

For two Hausdorff locally compact nonarchimedean groups with left Haar
measures, the inverse of `regularHomCompactCompletionEquiv` evaluates a
completed vector on a Hecke test. This evaluation is complex-linear in
each argument, using a compact-open right unit for the test. Composing
evaluation with a linear functional on the original representation gives
a map to the algebraic dual of the restricted right regular representation.
The translation law makes this map an intertwiner. Its smooth part and
the transpose identity for left Haar measure identify the integrated
action on a smooth completed vector with precomposition by the right
Hecke action on the input test.

Normalized compact-open indicators in the source group are cofinal among
Hecke idempotents. If a regular-module map is fixed by an idempotent,
it is fixed by a normalized indicator that acts as a unit on the idempotent.
Averaging on the right regular representation then shows its completion
is fixed by that compact open subgroup. Conversely, a subgroup-smooth
completed vector is fixed by a compact open subgroup inside an open
stabilizer. The integrated action of its normalized indicator fixes the
vector, so inverse evaluation gives an element of the nondegenerate
part of the regular Hecke Hom.

`heckePseudoRestrictionCompactCompletionIso` gives the comparison in
the nondegenerate Hecke module category. Its inverse applies inverse
regular Hom evaluation to a smooth family. For an intertwiner, the
component maps on the completion correspond to postcomposition on
the regular Hom, which proves naturality. The isomorphism
`smoothPseudoRestrictionCompactCompletionIso` transports the
comparison along the equivalence from smooth representations to
nondegenerate modules for the source group. It uses this equivalence
as an explicit input and uses the common carrier universe of the
smooth Hecke functors.
