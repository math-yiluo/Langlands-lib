# Restricting fixed central characters to the moving lattice

Arthur, *The Endoscopic Classification of Representations* (2013), §3.2, printed p. 136, takes
\[
 T=(Z(\widehat G^0)^\Gamma)^0,\qquad
 \kappa_G=Z(\widehat G)^\Gamma\cap T=T^{\widehat\theta}.
\]
He identifies $\pi_0(\kappa_G)$ with $(T/(T^{\widehat\theta})^0)^{\widehat\theta}$ and writes in (3.2.5)
\[
 |\pi_0(\kappa_G)|^{-1}
 =|\det(\mathrm{Ad}(\theta)-1\mid\mathfrak a^{G}_{G^0})|^{-1}.
\]
The lattice formulation here makes explicit the lifting condition on this identification.

## The groups and the map

Write $X=X^*(T)$ and let $\theta$ denote pullback on $X$. The points of `Kappa` are homomorphisms $X\to\mathbb C^\times$ fixed by all powers of $\theta$, with the topology induced by evaluation. In particular `Components (twistPowers θ)` uses the complex topology. Put $d=\theta-1$. The character module of the fixed diagonalizable group is the cyclic coinvariant module $X/dX$. Quotienting this module by its torsion gives the characters of the connected fixed torus. The kernel of the composite map from $X$ is consequently the character lattice $S$ of the quotient torus. This is `movingLattice`, defined by inverse image of torsion. The induced action `movingTwist` on $S$ gives the fixed points of the quotient through `torusFixed`. The canonical map `kappaRestriction` is restriction of characters from $X$ to $S$.

## Statement and normalization

`KappaStatement` assumes that $X$ is a finite free integral lattice and that $d^2x=0$ implies $dx=0$ (semisimplicity at the eigenvalue one). It asserts that $S$ is the saturation of $dX$, both the component group and the fixed points on the quotient are finite, and restriction induces a group isomorphism onto its image. With $r$ the restriction map, its numerical assertion is
\[
 |\pi_0(\kappa_G)|\,[(T/(T^{\widehat\theta})^0)^{\widehat\theta}:\operatorname{im} r]
 =|\det((\theta|_S-1)\otimes 1\mid S\otimes_{\mathbb Z}\mathbb R)|.
\]
`movingDet` uses the real character space of this quotient torus. The statement is internal to the character lattice and does not presuppose a comparison with a particular reductive group's real vector spaces. It also asserts surjectivity if $X=\ker d+S$, which suffices for the unmodified identification in the identity and fixed-vector-free cases.

The index accounts for a genuine obstruction. For instance, on two copies of the multiplicative group with the factors exchanged, the fixed torus is the connected diagonal. The ratio of the coordinates identifies the quotient with a multiplicative group acted on by inversion. Its two fixed points have only one fixed liftable value, namely $1$. Thus the fixed points of the quotient cannot in general be identified with the component group merely from the torus hypotheses.
