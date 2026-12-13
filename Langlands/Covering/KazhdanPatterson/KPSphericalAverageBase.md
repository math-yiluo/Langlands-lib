# The spherical congruence average at the identity

This gives the initial value for comparing the permutation averages arising
in the spherical calculation of Kazhdan–Patterson (1986), Proposition 3.6.
For dominant $b$ and a lattice character $\omega$ compatible with the central
character, `congruenceAverage_one` gives
$$
J(1)=\frac{\omega(b)}{\delta^{1/2}(\varpi^{n b})}
$$
at every finite index level used to form the average.

Indeed, `exists_upper_lower_of_reduction_one` factors each element in the
kernel of reduction as an integral upper unipotent times an integral lower
triangular element. The two invariances of `cartanValue` remove these factors
on the left and right respectively. At the identity the spherical vector on
$t(b)$ equals $\omega(b)$ by `sphericalVector_apply`. The finite mean preserves
this constant after division by `cartanFactor`.
