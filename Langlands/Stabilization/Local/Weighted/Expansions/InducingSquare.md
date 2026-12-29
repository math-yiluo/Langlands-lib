# The restriction square from transported inducing models

`InducingSquareStatement` gives the commutative square of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.6, pp. 335–338, under explicit geometric and operator comparisons. It treats the almost compact map and its restriction to compact tests.

Let $X,H$ be `PhiCoordinates`. Each includes the height charts, compact orbital quotient, spectrum and unique linear map representing the weighted coefficients by trace coefficients. Assume both height lattices are full and the traces of $X$ are continuous in the torus parameter and separate compact invariant classes.

`InducingSquare` specifies the test and invariant class restriction maps, their compatibility with height slices and almost compact components, and the quotient parametrization with matching Haar probabilities. `TwistAxes.DualCoordinates` supplies the extra abelian quotient with dual measures and normalized vertical parametrization. At each embedded height its vertical phase is the inverse evaluation at the twisting point.

At each source spectral index, one `InducingModel` realizes the weighted characters and another the Levi traces. Each includes an untwisting chart with compatible Haar measures, admissible actions with admissible restrictions, an open central kernel common to the parameter family, and the equivalences of `TwistAxes.Transport` for continuous compact characters. The transported traces are continuous. In the weighted comparison the compact test restricts along the chart. In the Levi comparison compact representatives of the two classes restrict along the Levi chart. The hypotheses identify the source traces after multiplication by the appropriate height phases and the ambient traces directly with the transported values. The same ambient twist indices occur for the two families. Only **continuous** compact characters require such an index.

Under these hypotheses, for each almost compact test $f$ on $H$,
$$
\phi_X(\operatorname{pull} f)=\operatorname{res}(\phi_H(f)).
$$
The second assertion specializes this identity to the inclusion of a compact test and its given compact restriction. Both coefficient comparisons are derived from transport and Fourier inversion. The construction of the inducing spaces, their normalized intertwining operators and the spectral realizations of the two maps remain inputs.
