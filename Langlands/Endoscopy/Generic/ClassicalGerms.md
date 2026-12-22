# Character coefficients at prescribed regular nilpotent matrices

`ClassicalGermsStatement` specializes the local germ calculation behind AGIKMS, Theorem D.1.2 and Appendix D.3, to two families. The implication from lattice data to a coefficient uses the ordinary Whittaker model. The analytic bounds and the lattice data are explicit hypotheses of the respective implications.

## The two specializations

In both cases $N$ is the set of nilpotent matrices in the Lie algebra. The chart condition is equality of the underlying matrix with the exponential throughout the source. Fix a nonzero scalar $c$ in the base field.

* For `evenPoints m d` over a `PadicField`, use $c\operatorname{tr}(XY)$. The regular condition $P(X)$ requires nilpotence, $X^{2m}\ne 0$ and `EvenNegative m d`, which tests the negative simple coordinates over splitting fields. The regular dimension is $2m(m+1)$.
* For the quasi-split unitary group of dimension $n+1$ attached to a quadratic field $E/F$ over a characteristic-zero nonarchimedean local field, use $\tfrac c2\operatorname{Tr}_{E/F}(\operatorname{tr}(XY))$. The regular condition requires nilpotence, $X^n\ne 0$ and a presentation as the transpose of `upper t` with all $t_i\ne 0$. The regular dimension is $(n+1)n$.

## What `ClassicalGerms` supplies

For a given group Haar measure, the conclusion includes regularity and right invariance of the measure, the local compactness and countability properties of the group, the Lie algebra module topology, and continuity and scalar compatibility of the action. The pairing is invariant, symmetric and nondegenerate. A chart at zero sending zero to one exists. Every point of $N$ admits a quotient orbital distribution.

Fix $X$ satisfying $P$ and any such distribution $R_0$ at $X$. For each representation index type, one obtains finitely many regular representatives $x_a$ satisfying $P$ and a character germ with `InvariantFiber` for an invariant map $χ$ whose fiber through zero is $N$. At a specified index $a_0$ the representative is $X$ and its regular distribution is exactly $R_0$.

Take a Borel structure, additive Haar measure, unitary additive character, character family, any exponential chart at zero sending it to one, and units $t_n$ tending to zero. For every member of the family and every distribution $Q$ giving that character on Fourier transforms of chart tests, assume that `LatticeInvariance` for its dilates by $t_n^2$ implies `LocalHoweBounds` on $N$. Then there are regular and lower coefficients giving `AtOne` with the chosen distributions and their square homogeneity. The resulting model satisfies `OrbitFiber` and `Orbital`, with invariant regular orbital distributions.

At any regular index $a$ for which `GermModel.Lattices` holds for $(U,ξ)$, one gets `AtOrbit` and

$$c_{i,a}=\mathbf{1}_{\{\text{the space of }(U,ξ)\text{-functionals on }π_i\text{ is nonzero}\}}.$$

Here `Lattices` includes both the Whittaker lattice tests and uniqueness up to scalars for the functionals. The statement makes no assertion that every normalization of the distribution satisfies those tests.
