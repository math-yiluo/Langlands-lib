# The single component of $\mathrm{SL}_2\times\mathrm{SL}_2$

Arthur's component condition in *A stable trace formula I*, §4,
pp. 51–53, involves the image of Galois cohomology under the map
from the simply connected cover. Here each factor and their product
are simply connected and semisimple. We use the identity maps for
the derived subgroup and its cover, by `SingleComponent.ofSimplyConnected`.

## The cocycle statement

`Hilbert90Statement` is the determinant-one form of matrix Hilbert 90
needed in this example. For any characteristic-zero field $k$, let
$c$ be a locally constant map from its absolute Galois group into
$\mathrm{SL}_2(\bar k)$ with
\[
 c(\sigma\tau)=c(\sigma)\,\sigma(c(\tau)).
\]
The statement asks for $g\in\mathrm{SL}_2(\bar k)$ with
$g c(\sigma)=\sigma(g)$ for all $\sigma$. The points are scheme
morphisms over $k$. The Galois action is precomposition with
`galArrow`. This statement is an input to the following construction.

## Reduction to one factor

For a simply connected semisimple group the displayed equation makes
the projected cocycle equivalent to the constant unit cochain, because
$g c(\sigma)\sigma(g)^{-1}=1$. For the product, the isomorphism on
geometric points commutes with precomposition. The two projections
of a locally constant crossed homomorphism therefore satisfy the same
conditions on each factor. Pairing their two solutions gives a solution
in the product. This proves `factor_trivialImage` and
`component_trivialImage` assuming `Hilbert90Statement`.

`kFamily` applies the single-component criterion to the product.
`componentLocalization` uses the matrix identification `changeIso`
for both the ambient group and its cover after extending scalars.
The compatibility square reduces to the identity maps on both sides.
