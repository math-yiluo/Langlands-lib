# Convolution by local level units

`kpTraceLevelUnit` describes an unnormalized unit for a subgroup $L$ and
a coefficient homomorphism $j$. Its value is one on $L$, it transforms
under $j$ by the prescribed character, and its nonzero set lies in
$j(A)L$.

For finite $A$, `kpTraceLevelUnit.convolution` shows that a continuous
compactly supported unit acts by a nonzero scalar on functions with the
same coefficient character and left $L$-invariance. Indeed, writing
$x=j(a)k$ on the support cancels the character values from the two
factors. The integrand equals $|f(x)|^2 b(y)$ since a finite character
has absolute value one. The integral of the squared norm is positive by
continuity and the value at the identity.

For central $j$, `kpTraceLevelUnit.square` gives the same integrand
identity over $y\in L$ for any two units with the same character, by
commuting the coefficient past $k^{-1}$.
`kpTraceTensorFactors.levelUnit` applies the support and genuineness
conditions to obtain such units on the local covers off a finite set.
Together with the elementary subgroup indicator calculation on the
linear side, this proves `kpTraceTensorFactors.squareTail`, the condition
from `KPTraceRestrictedConvolution` for both restricted products.
