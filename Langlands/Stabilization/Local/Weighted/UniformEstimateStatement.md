# An exponent independent of the point and the test

`UniformEstimateLaws` gives a sufficient criterion for Mœglin–Waldspurger, volume 1, II.1.7(2)–(3), p. 198. Assume `FiniteDescent` for a system of perturbations with a fixed source and ambient row. The noninvariant power estimates are uniform in the source point at each level, with exponents allowed to differ between levels. The matching hypotheses on the charts and rows are described in `UniformEstimate`.

There exists $s>0$ such that for every source point $p$ and compact test $f$ there is $C>0$ with

$$ \left|I_M^G(d_p,[f])-\sum_l c_l(p,t)I_{Z_l}^G(d_l(t),[f])\right|
\le C r_p(t)^s $$

for all sufficiently close perturbations in general position. Here $d_l(t)$ is the translated geometric input and $c_l(p,t)$ the modified Levi correction. The sum tends to the invariant value, which equals the `limUnder` of that sum on the indicated filter.

The order of the quantifiers permits the constants and neighborhoods to depend on $p$ and $f$. Taking the scales to be the norm of the local exponential coordinate of II.1.2, p. 187, gives the distance convention of the printed estimate when the scale hypotheses hold. The criterion leaves the noninvariant estimates, the existence of the matching data and the compact height laws as hypotheses.
