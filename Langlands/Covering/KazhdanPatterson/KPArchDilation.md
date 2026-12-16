# Positive central dilation of the archimedean transfers

`KPArchRadial.DilationLaw` records two properties of a weighted substitution on a cover of the real or complex matrix group. If two projected matrices differ by a scalar factor $e^{ns}$, the substituted matrices differ by $e^s$. Over all lifts of all positive multiples of a fixed matrix the weights take only finitely many values.

These properties follow from the radial formulas in `KPArchComplexStar` and `KPArchPolarLift` when the character has finite image. Dilation adds to the logarithm of the radius and leaves the normalized matrix and distance parameter unchanged. The radial representative divides the logarithmic shift by the degree. The weight for the constant function on the complex side is a fixed radial factor times a character value. For the real double cover the same argument with the half transfer also allows the value zero.

`DilationLaw.along` applies this observation to a family parametrized by a preconnected space. Continuity of the weight along the family makes it constant because its image lies in a finite subset of the complex plane. The lemma only asks for continuity of this composite, so it can also be used when individual lifts are chosen without a continuity condition.
