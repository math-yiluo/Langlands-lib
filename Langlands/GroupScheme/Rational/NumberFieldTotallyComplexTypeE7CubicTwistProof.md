# Isotropy of cubic pure twists of quasi-split E₇

The proof concerns the actual twisted group in
`NumberFieldTotallyComplexTypeE7CubicTwistIsotropyStatement`. The local
identification supplies an isomorphism over the cubic extension. The
quasi-split E₇ theorem gives a split maximal torus of the original group.
Its base change transports to a split maximal torus of the twisted group
over the cubic field. Simple connectedness descends from the extension, and
the isomorphism over the separable closure identifies the actual absolute
Cartan matrices. This gives a numbered split E₇ pinning over the cubic field.
The local identification already supplies the comparisons used by the proof.

Assuming anisotropy, the cubic parabolic intersection yields either a
non-A, non-E₆ anisotropic factor of rank at most six over a finite separable
extension, or a semisimple derived group of dimension at least 78 admitting
a closed embedding over the cubic field into the E₆ derived Levi. The
extension in the first case is a totally complex number field. Trialitarian
D₄ isotropy and the rank-six classification argument exclude this case.
In the second case, equality of dimensions makes the Levi embedding an
isomorphism. The isotropy reduction for cubically split E₆, with the same
trialitarian input, excludes this case. A coordinate copy of the
multiplicative group in a nonzero closed split torus gives the desired
closed subgroup.

The geometric dichotomy is `typeE7CubicSplitFactorDichotomy`, built on
`typeE7CubicSplitLargeSubgroup`. The trialitarian input
`NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement` is obtained
from `numberFieldTotallyComplexTrialitarianTypeD4Isotropy_of_quadraticQuasiSplit`,
`numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing` and
`totallyComplexQuasiSplitTrialitarianCocycleVanishing`.

This follows the cubic E₇ argument of Platonov and Rapinchuk, *Algebraic
Groups and Number Theory* (1994), §6.8, Lemma 6.32 and the argument on
printed pp. 380–382, with the lower-rank isotropy results of Theorem 6.26,
printed pp. 352–356. The registered source is
`platonov-rapinchuk-1994-algebraic-groups-number-theory`
(SHA-256 `c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`).
