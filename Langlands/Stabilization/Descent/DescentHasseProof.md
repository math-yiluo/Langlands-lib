# Proof of the simply connected cocycle calculation

`descentHasse` proves `DescentHasseStatement` following MW, vol. 2,
VII.7.7, pp. 891–892, (9)–(11).

First form the cocycle $e=\partial(mx)\kappa\gamma$ in the adelic group.
`centralProduct` checks the cocycle law when multiplying on the right by
a central cocycle. In expanding $e(\sigma)$ we move the inverse of
$\sigma(m)$ past the two central factors. To identify this expression
with $\iota(\alpha\delta)(\sigma)$, commute $\delta(\sigma)$ past
$\alpha(\sigma)$, expand the latter, then move the image of $\delta(\sigma)$
past $m$. Substitution of (7) cancels $\beta(\sigma)$ with its inverse
using centrality of $\kappa(\sigma)\gamma(\sigma)$. Injectivity of
$\iota$ gives the cocycle law for $c=\alpha\delta$ in $S$, where local
constancy follows by pointwise multiplication.

For $\sigma$ in a decomposition group, evaluate $e$ and use the two local
trivializations. The identity `boundary_prod_central` combines boundaries
whenever the boundary of the second factor is central at $\sigma$. Applying
it twice gives $\partial t_v$ for $t_v=(mx)_v k_v g_v$.

The element $t_v$ witnesses equality of the localized class with the
neutral class in the cohomology quotient. The assumed neutral-fibre
principle supplies equality of the global classes. Unpacking this quotient
equality gives $Y$ with $1=Y^{-1}c(\sigma)\sigma(Y)$, hence $c=\partial Y$.
Finally `fixed_of_boundary_eq` uses equality of the two local boundaries
to show that $t_v^{-1}(\iota Y)_v$ is fixed, giving (11).
