# Inducing maps and Levi Jacquet integrals

`twoBlockInducedMap` is the map on the actual normalized smooth inductions induced by two maps of the Levi factors. Evaluation of the induced image at any group element applies `pairIntertwiningMap` to the original value.

`hasLeviJacquetIntegral_twoBlockInducedMap_iff` identifies the stabilized function after the induced map with the function for the two pulled-back forms. The proof checks their scalar integrands at each cell coordinate, so both stabilization assertions use the same test subgroups and measure.

`twoBlockLeviJacquetFunctional_inducedMap` assumes that each new factor form pulls back to a scalar multiple of the corresponding original form. The outer Jacquet form then pulls back to the product of those two scalars times the original outer form. The proof scales the stable integral and applies uniqueness from common admissible truncations.

This is the pullback along an induced map used in the induction-in-stages argument of Shahidi, *On Certain L-Functions*, American Journal of Mathematics 103 (1981), printed pp. 338–340. The two-block cell evaluations are those of Shahidi, *Fourier Transforms of Intertwining Operators and Plancherel Measures for GL(n)*, American Journal of Mathematics 106 (1984), printed p. 72, equation (0.2).
