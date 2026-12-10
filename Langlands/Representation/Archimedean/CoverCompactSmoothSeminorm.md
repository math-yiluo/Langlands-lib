# Left derivative seminorms on smooth compact sections

The compact model uses smooth functions on the compact lifted maximal compact
subgroup of a finite central cover, with complex Banach coefficients and right
Levi covariance. Bernstein and Krötz describe derivative Sobolev seminorms in
§2.4.2 (p. 10), and their proof of Theorem 12.8 uses rapid decay of compact-type
coefficients and a Neumann correction in §12.1.5 (pp. 63–64).
[Smooth Fréchet Globalizations of Harish-Chandra Modules, arXiv v3](https://arxiv.org/abs/0812.1684v3)

`compactSmoothToContinuousMap` puts a smooth compact section in the
supremum-norm space of continuous functions. `compactSmoothLeftWord` applies
the iterated left translation derivative as a linear map. The original right
covariance persists under left derivatives. The proof compares evaluation
at a right translate with evaluation followed by the inducing action, then
uses the equality of the resulting translation curves to identify their
derivatives. The right smoothness of every left word derivative follows
from the mixed derivative identities.

`compactSmoothLeftSeminorm` uses a real basis of the compact Lie algebra. It
sums the supremum norms of the left derivatives indexed by basis words of
length at most the given order, including the empty word. The finite sets of
words are nested, so their sums are increasing.
