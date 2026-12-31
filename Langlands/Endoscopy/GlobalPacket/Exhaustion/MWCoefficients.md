# Geometric coefficients in the twisted Hecke comparison

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, VI.5.4 (p. 696), VII.3.6 (pp. 793–794), X.8.1 and X.8.5
(pp. 1241 and 1247), recover the geometric identity on the remaining
classes after spectral stabilization. This module applies that argument to
the data of the [twisted Hecke comparison](../../../Stabilization/Global/HeckeFromMW.md).

`mwSituation U W` uses the discrete model of `U`, the spectrum with
coefficients `d` and norms `N`, the **same** adelic endoscopic family `B`
and the geometric sides of `W`. At each level the formula relates the
expansion for `B` to its geometric difference by `W.regroup`. The
Hecke diagram supplies `B.Exhausts false`. The model realization and
endoscopic inputs come from `U.realizes` and `U.endoscopy`.

`MWInduction` inserts this situation into a family over the same number
field. Each step can use both global identities at strictly smaller
dimension. The distinguished step must supply `W.Induction`, spectral
separation and independence of the orbital integrals on isolating tests.
In the presence of remaining classes, separation requires the exceptional
inputs of `Formula`. `MWInduction.single` uses an empty auxiliary family
when the distinguished inputs are already available.

`MWInduction.recover` applies `closing` with `tripletDescent`. The resulting
`MWRecovery.atLevel` gives the identity at every pair of spectral labels,
equality of the two rows of individual coefficients on each remaining
class, and equality of class distributions everywhere. For a system `R`
covered by these occurrences the conclusion includes `R.VI54Statement`.
For each parameter presentation of this very system it gives the exceptional
part of VI.5.4. The two localization sums from `parameterLocalization`
then allow `exceptionalParameters` to complete VII.1.10(i), assuming centre
compatibility and the identity off the exceptional parameters. This step
uses the singleton fibre over an exceptional parameter.

`MWInduction.comparison` passes the pair identity to `ComparisonData.of_pairs`.
This gives the Hecke conclusions, including `d = B.coefficients` and the
trace comparison on the original model. Each term of the geometric
difference vanishes by class equality. `W.regroup` gives the corresponding
zero for the expansion. The construction is conditional on the indicated
realizations, local comparisons and analytic hypotheses. Identifying the
individual geometric summands with particular representatives on the
Hecke side requires a choice of compatible coordinates beyond the equality
of regrouped differences.
