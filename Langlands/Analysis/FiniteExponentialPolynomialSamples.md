# Exact recovery of polynomial-exponential coefficients from samples

`finiteExponentialPolynomialSamples` gives one finite set of real sample
points for a finite set of distinct complex exponents and a polynomial
degree bound. A linear map recovers every coefficient of every polynomial
from the sampled values of their exponential-polynomial sum.

The coefficient arrays form a finite-dimensional vector space. Evaluation
along the real line gives a family of linear functionals on this space. The
linear independence of polynomial-exponential terms gives zero common
kernel, so a finite subfamily still has zero common kernel. The left inverse
of the resulting sample map recovers the array.

Exact recovery lets one compare the coefficients recovered from different
base points along a ray. The contribution of a finite exponential-polynomial
part can be canceled before estimating the difference.
