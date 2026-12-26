# Rigidity of framed torsors at a field parameter

Fix a morphism $\operatorname{Spec}\Omega\to B$ from the spectrum of a field,
a smooth proper $X/B$ with integral fibre there, and a parameter $a$ on
that fibre. Suppose the mark $x$ lies in the regular semisimple locus.
The toral map is finite flat surjective and étale over the regular open.
The outer splitting cover is finite étale surjective. The commutative group
$J$ is separated over the coefficient space, and a torus evaluation at $a$
extending the regular chart is given.

* `TorusEvaluation.field_injective` shows that restriction of sections of
  the specialized centralizer to the mark is injective on every test over
  $\Omega$.
* `TorusEvaluation.field_thin` deduces that there is at most one arrow
  between any two framed torsors, assuming also that $J$ is flat and
  locally of finite presentation.
* `RigidifiedRepresentation.ofFieldEvaluation` builds a rigidified
  representation given a smooth commutative group scheme representing the
  classes and a compatibility of multiplication with contracted products.
  The forward implication from injectivity to uniqueness of arrows used by
  this constructor does not require the last two hypotheses on $J$.

By the regular mark and the cameral reducedness lemma, the regular open is
dense and the cameral cover is reduced. Passing to the outer cover preserves
reducedness. The inclusion of the regular open is quasi-compact and
schematically dominant. Both properties persist on the test curve since
the test is flat over the field. Pull back the split cameral cover and its
tautological frame to this curve. The mark is a closed section and its
square is Cartesian by `regularTorusChart`. Hence `MarkedCover.testEmbedding`
detects functions on the pulled back cover by restriction to the marked
fibre. Apply `restriction_injective` in that frame with the evaluation
`onTestParameter`. It suffices to have the evaluation over the original
field, even if the test has nilpotents. Finally the difference of two framed
arrows is a section trivial at the mark, so the two arrows coincide.

This is the uniqueness argument for a fixed fibre of the rigidification in
Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §4.5.6 and
Proposition 4.5.7, pp. 62–63, using Lemma 4.5.1 and (4.5.4). The construction
leaves existence of a smooth multiplicative representation of classes open.
