# Opposite products from complex root orbits

This module connects the complex compact kernel calculation to product tests for a pair of meromorphic families in the smooth compact picture. It is a reduction for the same-Levi normalization of AGIKMS, Appendix A.6, p. 151.

## Compact restrictions

For each pair of fixed pictures, let $X,Y$ be linear maps from the corresponding smooth inductions into $C(\mathrm{SU}(2),\mathbb C)$. `Orbit` for a family $A$, an integer $m$ and a complex function $g$ requires the following for each compact-finite source vector $F$.

* $XF$ transforms on the left by $e^{imt}$ under $\operatorname{diag}(e^{it},e^{-it})$.
* On a set accumulating at a finite parameter, $\Re g(z)>0$, $\Im g(z)\ne 0$ and the restriction under $Y$ of the picture transport of $A(z)F$ equals $T_{g(z)} XF$. Here $T$ is `convolution` from `ArchimedeanWallComplexConvolution`.

The opposite family $B$ uses the same weight, the maps in reverse order and the parameter $-g$. These conditions leave identification of the initial group integrals with the compact chart to the application.

## Proof of the product tests

`Weight.orthogonal` uses Haar invariance under the diagonal circle. If $|p-q|\ne |m|$, translation through $\pi/(p-q+m)$ changes the sign of the integrand in the bilinear pairing of a power $P_{v,p,q}$ with a function of weight $m$. Its integral vanishes.

Assume admissibility of the target, meromorphic tests for $A$ and differentiability of $g$. Pairing with any fixed power after restriction is a linear test on the picture. The finite-dimensional expansion of a compact-finite input yields meromorphic dependence and continuity at parameters where the family has continuous tests. `Orbit.eval` continues the identity of `pairing_convolution` from the given accumulating set to each such parameter with nonreal $g(z)$.

`Orbit.product` applies this twice at common continuity points, using preservation of compact finiteness under picture transport and admissibility on both sides. For matching absolute weights `ComplexKernel.opposite` gives the reciprocal of `inducedPair` at $|m|,g(z)$. For all other powers both pairings vanish. Separation by the powers proves the product identity on the whole compact restriction.

Finally `productTests` assumes a collection of such restrictions whose source values at the identity separate vectors, curve regularity in each direction, a nonreal value of $g$, and agreement of the density with `inducedPair` along $g$. A punctured neighborhood of that parameter supplies common continuity and nonreal values. The restricted identities then give `ProductTests` for the full picture.
