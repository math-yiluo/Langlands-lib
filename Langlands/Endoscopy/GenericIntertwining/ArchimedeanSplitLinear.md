# Logarithmic coordinates for a split wall

This module derives a coordinate formula for the quotient integration in the split steps of the reduction of AGIKMS v3, Theorem 1.8.1, §§1.7 and 2.1–2.3. It uses the full upper-root chart of `SplitRadical` and the identification `ambient_reverse` from `ArchimedeanWallImages`.

The chart makes the nilradical subgroup abelian. `commute` applies `commute_of_forall_exp_smul` twice, once for each variable of the commutation relation for exponentials. Consequently the logarithms commute in the ambient algebra. The exponential takes addition of these logarithms to group multiplication. This proves additivity of the chart followed by the nilradical logarithm. For homogeneity, `Wall.radical_line` determines the image of the real line through any field element from the image at parameter one. The result `logCoord` is a linear equivalence over the reals, also when the field is complex.

For a minimal inner parabolic and the specified Weyl representative, `integrationCoord` transports this equivalence to the reverse space of the ambient lift. Equality of the two exponentials follows by embedding into the ambient units. Passing to quotient classes then gives

$$
  \mathrm{expDomain}(\mathrm{integrationCoord}(x))
  = \mathrm{quotientEquiv}(\mathrm{quotient}(x)).
$$

`ambientMeasure_eq_map` pushes the field measure along this equality, using measurability of each factor. It applies to any additive Haar measure in the chart. A comparison with a chosen root volume also requires the change of basis in the reverse space.
