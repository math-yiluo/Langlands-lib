# Products of regular orbital families

`ChartOrbitalFamily.exists_product` gives the product formula for stable
sums needed in the comparison of Clozel (1990), §6.1, pp. 282–285.
It works for coordinatewise twists on a finite product, including the
identity twist. The ambient measure is the product measure. Each centralizer
measure, pushed into the ambient group, is the product of the corresponding
pushforwards in the factors.

`productReps` enumerates tuples of representatives by a finite ordinal.
Twisted conjugacy in the product holds precisely when it holds in every
factor, by projecting or assembling the conjugating elements.

The centralizer is likewise the product of the factor centralizers. The
compatible product quotient measure theorem identifies the left quotient
with the product of the left quotients as measure spaces. The orbit function
of a pure tensor is the product of the orbit functions in these coordinates.
Fubini gives the integral formula, and the span of pure tensors gives
integrability for every Schwartz–Bruhat function. Summing over the tuples
of representatives then yields the product of the local stable sums.
