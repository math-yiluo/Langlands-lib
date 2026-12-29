# Opposite product from compact orbits at a multipliable root

This is an internal criterion for testing the unnormalized operators of AGIKMS, Appendix A.6, p. 151. It uses the compact model in `ArchimedeanWallHeisenbergConvolution` and the continuation argument of `ArchimedeanWallComplexOrbit`.

Let $A$ be a family of intertwining operators with parameter $z$ on a complex line. Fix pictures at $x,y$, and let $X,Y$ map these pictures linearly to continuous functions on $\mathrm{SU}(2)$. For an integer $m$ and an entire function $g$, `Orbit` asks that for each $K$-finite source vector $F$ there is a set accumulating at a finite point on which

$$
Y(A(z)F)=A_{m,g(z)}(XF),\qquad \Re g(z)>0,\quad \Im g(z)\ne0.
$$

Here the left side uses transport to the fixed pictures and the right side uses `convolution`. There is no condition on the circle weights of $XF$.

Assume $e\in\{0,1\}$ has parity $m+1$. Under admissibility of the target coefficient and the meromorphic test hypothesis, `Orbit.eval` continues the equality paired against any polarized power of degrees $j,l$. It holds with multiplier `eigenvalue` at $g(z)$ whenever the tests are continuous at $z$ and $g(z)$ is nonreal. The proof uses `test_linear` for the left side and meromorphicity and continuity of the explicit multiplier for the right.

Suppose also that $B$ in the other direction satisfies the analogous conditions with the same $m$ and parameter $-g$. At a common such point, `Orbit.product` gives

$$
X(B(z)A(z)F)=\big(\operatorname{inducedPair}(|m|,g(z)/2)\,\operatorname{realPair}(e,g(z))\big)^{-1} XF.
$$

Indeed, the intermediate vector remains $K$-finite. For every pair of degrees, `opposite` gives exactly this scalar. The polarized tests separate continuous functions by `ComplexKernel.eq_zero_of_power`.

Finally suppose there is a family of these pairs $X,Y$ for which evaluation of the $X$ at the identity separates the source picture. With curve regularity in both directions, a point at which $g$ is nonreal, and the displayed density before inversion equal to the wall density as functions of $z$, `productTests` obtains `ProductTests` on the line. The equality of vectors follows at common continuity points in a punctured neighborhood, and then gives the scalar coefficient tests. The criterion leaves the realization of the compact integrals and the identification of the wall spectrum as hypotheses.
