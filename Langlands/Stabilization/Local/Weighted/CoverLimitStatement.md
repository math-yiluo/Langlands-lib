# Central covering and the limit of the modified weighted orbital integrals

`CoverLimitLaws` formalizes the passage to the limit in the proof of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.3.3, p. 350, for the modified family of II.1.5. The calculation for
unipotent generators there applies whenever the following data match.

`RootParameters` records a common Euclidean realization of the root set,
the initial and final Levi spaces and a pair of values at every nonzero
restricted root. `movingRoots` uses the projected modified coefficient
vector and the real base of the root power at the perturbation. It records
the inputs used to compute `movingCoefficient`, the regular value of the
chamber sum for the indicated Levi. For fixed spaces and roots, equality
of those pairs on the nonzero restrictions implies equality of the records
and of the two Levi coefficients. Comparing the records across the covering
requires choosing common coordinates for these root data.

Assume `ArthurTermsStatement` and the point, measure and Iwasawa
comparisons of `CoverPerturbedLaws`. On a common nontrivial filter let
the perturbations approach one off the respective root walls. Assume the
moving point conditions and equality of the records for the matched Levi
indices eventually along this filter. Then the modified sum of the
projected generator divided by its Levi double-class number eventually
equals the character average of the star sums. If `PointPerturbation.Converges`
holds for the indicated corrections on both sides, the same identity holds
for the `modifiedValue` integrals. The coefficients in the average are
\(\omega(i(u))/|U|\), independent of the perturbed points. The statement
uses the matching of the projected vectors as an input, the comparison
in III.3.2(1) in the unipotent application.
