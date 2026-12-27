# Comparing charts on a rational orbit

The definition of the modified weighted integral and the extension by linearity in Mœglin–Waldspurger, volume 1, II.1.5, pp. 194–196, use fixed auxiliary data. `PointFamily` permits separate perturbation charts for the individual points. `Alignment` lists the comparisons used to transport the formulas between two such charts.

For the conjugate $q=x^{-1}p\alpha(x)$ and a fixed ambient row, the semisimple parts are required to correspond by $x$. A map on the perturbation parameters sends the source general-position filter to the target filter in the sense of `Tendsto`. Eventually the central elements agree. A bijection of Levi indices identifies the weight functions on the ambient group. Eventually the corresponding modified Levi coefficients agree for all indices. These conditions concern parameters, weights and correction families before integration.

`atRow P g` selects row $g$ for reading the ordinary generator. The equality of bottom orbital integrals follows from coherence. This lets the proof compare measures in the same row in which it computes the weighted integral.
