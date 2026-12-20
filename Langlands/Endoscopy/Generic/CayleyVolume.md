# Local Haar volumes in Cayley coordinates

`CayleyVolumeStatement` concerns a proper ultrametric normed space $V$ over
a nontrivially normed field $F$ of characteristic zero. Let $G$ be a
second countable Hausdorff topological group and $A$ a complete normed
$F$-algebra. Fix a monoid homomorphism $\rho:G\to A$ and a continuous
linear map $i:V\to A$ with continuous linear left inverse $p$.

Suppose $e$ is a homeomorphism between open sets in $V$ and $G$ sending
$0$ to $1$, and that for $y$ near zero we have

$$\rho(e(y))(1-i(y))=1+i(y).$$

Then `LocalHaarChart e` holds. There are choices of additive Haar measure
on $V$ and left Haar measure on $G$ for which every compact set in a fixed
neighborhood of zero has compact image of the same volume.

This is an auxiliary local calculation for the orbital scaling used in
AGIKMS (arXiv:2410.13504v3, Appendix D.3, pp. 183–184). The equation
allows the same calculation for the ambient group and the stabilizer
when their Cayley charts are available. `RadicalModulusStatement` uses
both volume comparisons. Constructing the charts and identifying the
infinitesimal stabilizer are separate steps.
