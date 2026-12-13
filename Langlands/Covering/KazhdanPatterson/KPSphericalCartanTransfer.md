# The linear transfer on spherical Cartan bases

This module derives the linear part of Kazhdan–Patterson, *Towards a generalized
Shimura correspondence* (1986), §3, Theorems 3.3 and 3.4, in positive rank.
It proves existence of the normalized ordinary and covered coset functions for
all diagonals, spanning on the cover, and a linear bijection of the two Hecke
spaces with the prescribed values on ordered diagonals. It does not address
convolution.

`exists_normalizedCartanTransfer` pairs two models of the same rank over the
same field. Their normalized bases have the common index set of decreasing
exponent vectors with last entry zero. The identity on this set gives the linear
equivalence `normalizedCartanEquiv` of the subspaces. Composing with inclusion and extending linearly
produces a map on all functions whose restriction is the given equivalence.
Only the restriction is prescribed.

`kpSphericalCartanTransfer` uses the ordinary model of degree one and the tame
cover model of degree $n$, with normalized integral splitting, the specified
torus cocycle and compatible characters. The full central character is genuine
and trivial on the intersection of the center with the lifted compact subgroup.
The ordinary character agrees with it on lifted scalar $n$th powers.

Both models give coset functions for every diagonal. The normalized basis on
the cover is a subfamily of these, giving the span assertion. For a diagonal
with nondecreasing absolute values, take out its unit factors and the common
uniformizer power given by its last valuation. The remaining exponent vector
indexes both bases. The diagonal comparison in `KPSphericalBasisNormalization`
expresses each prescribed function as a scalar multiple of its basis vector.
The scalar factors agree by compatibility of the characters, so the linear
map has the required value on the original functions as well.
