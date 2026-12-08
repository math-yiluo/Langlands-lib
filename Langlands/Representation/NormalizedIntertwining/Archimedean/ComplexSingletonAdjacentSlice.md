# Boundary injectivity of complex adjacent singleton operators

`ComplexSingletonAdjacentBoundaryInjectivity` concerns irreducible admissible tempered \(\mathrm{GL}_1(\mathbb C)\) blocks. For each \(a\in\mathbb C^\times\), every regular normalized value for \(\psi_a\) at the transposition exchanging \(i\) and \(j=i+1\) is injective when \(\operatorname{Re}(s_i-s_j)=0\).

At each ambient compact point \(k\), restrict \(g\mapsto f(gk)\) along the embedding of \(\mathrm{GL}_2(\mathbb C)\) in rows \(i,j\). `ComplexBlock.res` identifies its target induction. The ambient Borel modulus adds the same shift to both exponents, so the adjacent exponent difference and both normalizing factors agree. The compact restriction of this slice stays fixed when the ambient section is transported by `changeExponents`.

The block embedding carries the signed rank-two chart into the ambient signed chart. On a sufficiently far right half-plane, the unnormalized integral of the slice at the identity therefore equals the ambient integral at \(k\), with the same self-dual measure on the common complex coordinate. The cleared normalization identities give equality of the cross-multiplied compact numerators there. The identity theorem extends that equality to all parameters. Dividing by the two regular denominators yields the comparison at \(s\).

The rank-two normalized operator is injective at the two equal real exponents by `complexSingletonAdjacentInjectivityAtEqualExponents`. Its compact equivariance gives equality of the output slices at all elements of \(\mathrm U(2)\) when two ambient outputs agree. Injectivity gives equality of the input slices. Their values at the identity recover the input sections on \(\mathrm U(n)\), which determines the sections.

This rank-two argument supplies boundary injectivity for the elementary complex exchanges in the reduction of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.1 (2), pp. 607–609.
