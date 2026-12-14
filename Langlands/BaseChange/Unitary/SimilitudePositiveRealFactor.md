# Nonvanishing of the real orbital factor

In the isolation argument of Clozel (1990), p. 295, the ordinary factors outside the prescribed place must be nonzero. `SimilitudePositiveRealFactor` is a sufficient condition at infinity in a `SimilitudeArchimedeanChart`. A compactly supported continuous test depends only on the scalar coordinates, has nonnegative real part and has strictly positive real part at the parameter.

`SimilitudePositiveRealFactor.value_ne_zero` assumes the scalar inclusion is a closed immersion. It proves nonvanishing after averaging over the positive diagonal and integrating over the ordinary conjugacy quotient for any compatible orbital measures.

The affine closed immersion induces a closed embedding on positive adelic points. Their finite projection is trivial, so the infinite projection still gives a closed embedding. Translation by the parameter preserves this property, and pulling the test back along this translated map gives an integrable function with compact support. Its real part is positive at the identity. The diagonal Haar integral therefore has positive real part.

Conjugation fixes the scalar coordinates. Consequently the averaged integrand on the conjugacy quotient is constant. The compact unitary factors surject onto the quotient because the scalar factors centralize the parameter. By `IsCompatible.measure_pos_lt_top`, the quotient has positive finite mass. Multiplication by this mass preserves nonvanishing.
