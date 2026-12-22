# Ordinary and stable orbital germs of the semisimple slice

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–14 and §4, pp. 55–56 uses the centralizer at the semisimple
class and approximation by strongly regular elements. This module
expresses a matching convention for regular germs, with the orbital
ratios of *A stable trace formula I*, §1, (1.4) and (1.6).

For a `RegularPoint`, `form` takes either the normalized ordinary orbital
basis vector or the sum over all the ordinary classes in its regular
stable class. Given `DistributionBasis.RegularNormalization`, `integral`
uses the compatible lifts and their quotient measures. `ratio` is the
common nonzero factor furnished by `RegularNormalization.orbitalRatio`.
For the ordinary class, `integral_eq` follows from that ratio. For the
stable class it follows by summing the equalities and pulling out the
common factor.

For a slice $J$ based at $s$, `ambientGerm` and `descendantGerm` are
linear maps from the respective test spaces to germs at `J.atOne`.
Thus `germ_eq_iff` compares orbital forms on $s d(y)$ and $y$ for all
simultaneous regular samples sufficiently near one. Under the two
regular normalizations, `germ_eq_iff_integral` identifies this condition
with the eventual identity
$$
 I_G(f) r_H = I_H(t) r_G
$$
on the chosen lifts. It follows by writing each form as its integral
divided by its own nonzero ratio. In the stable case the kernel
characterization of stably null tests makes their germs zero on either
side. These statements describe equality of germs and do not assert
that a matching test exists for every input.
