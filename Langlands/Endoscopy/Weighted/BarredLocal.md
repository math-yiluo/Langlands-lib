# Local standard equations for barred Levis

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
Theorem 16.6, equation (16.1.1), p. 152, supplies the model for the
standard positive characteristic input. `BarredLieRow.LocalModel`
connects `StandardLocalIdentity` on a Laurent series field to the
all-regular assertion used in the barred sum of Waldspurger, *À propos
du lemme fondamental pondéré tordu*, §6.1, p. 158.

A model gives root induction with the two actions and Levi systems of
the row. It has a real frame and local data on the target field. The
charts of `StandardRowComparison` relate the weighted and induced rows
to those of the barred diagram. Normalizations are required on the
ordinary model and on all its induced models. The remaining geometric
hypotheses are the Levi directions, a stable chamber, invariance of the
frame and `PositiveModels` on the comparison field. The last condition
includes the inducing character on the positive characteristic side.

`Source` asks for `StandardLocalIdentity` on the Laurent series field
of the target residue field, for this induction and frame and every
realization there. The identity has its own Weyl order, splitting,
chamber, frame, normalization and integral parameter hypotheses. This
module takes the identity as input.

`placed_rank` bounds the rank of the ordinary datum by that of the barred
ambient datum. The character map of its placement is surjective on the
cocharacter lattices, and the perfect pairings identify the two lattice
ranks within each datum. Thus `allRegular` needs a rank bound only on
the barred ambient datum. It assumes `WaldspurgerGood` for that bound,
nondivisibility of the order of the splitting quotient by the residue
prime, and weighted facet independence. These prime tests are explicit
additional assumptions. The proof uses `LocalData.of_positive_models`
with `ordinaryKernel` in both fields and `toralIntegralStatement` for
support. It transports the resulting equation back through the charts
at every regular parameter, including those outside integral support.
