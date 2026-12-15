# Phase reduction with one rational diagonal

`HasFrameLeviReduction` factors the phase transformation $D$ given by a
positive real dilation followed by a real shear. It requires a word
$\gamma$ in the rational shears and the phase rotation, a rational unit
$d$, a scale $s\geq1$ and a residual permutation $k$ satisfying
$$L_d\gamma D = A_s k,$$
where $L_d$ is `framePhaseLevi` and $A_s$ is `framePhaseScale`.
The residual permutations must admit a common linear growth bound on the
real phase coordinates and send each finite compact set into a common
compact set on the finite coordinates.

`hasFrameLeviReduction` proves this for finite-dimensional simple rational
algebras in which every nonzero element is invertible. Use
`hasStandardColumnReduction` with the symmetric real modulation parameter.
`StandardColumns.hasFrameLeviFactor` and `HasFrameLeviFactor.realize` give
$L_d\gamma$ acting by the resulting rational matrix on the right.

Expanding $A_s^{-1} L_d\gamma D$ shows that the real output coordinates
are right linear combinations with coefficients in the compact set of
scaled deformed columns. Each combination is bounded by twice the column
norm times the input norm. At the finite places the coefficients are the
finite images of the original columns. The image of the product of the
compact input set and two copies of the compact column set under these
continuous combinations gives the required common compact set.
