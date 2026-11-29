# Central cocycles on finite products from block restrictions and commutators

Let \(\sigma\) and \(\tau\) be normalized cocycles with a common central
coefficient group on a finite product of groups. Assume they restrict to
the same cocycle on each factor, and that the ratios
\(\sigma(x,y)/\sigma(y,x)\) and \(\tau(x,y)/\tau(y,x)\) agree for points
from distinct factors. The pointwise ratio \(\kappa=\sigma/\tau\) is
also a cocycle. It is identically one on a single factor and is
symmetric on pairs from distinct factors. In its extension the
distinguished sections on the factors are therefore homomorphisms and
the images of distinct factors commute.

The universal property `MonoidHom.noncommPiCoprod` combines these
homomorphisms into `productRatioSplitting`. Projecting this map back to
the base gives the identity, checked on each factor. The inverse of the
coefficient of the splitting gives a cochain comparing the original
cocycles. `productCoverEquiv` is its extension equivalence preserving the
base and the coefficient group.

The comparison is used for the block formula of Banks, Levy, and
Sepanski, *Block-compatible metaplectic cocycles*, §3, Theorem 11,
printed pp. 156–158 (PDF pp. 26–28). The finite product argument is an
algebraic consequence of the same-block and cross-block input laws.
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
