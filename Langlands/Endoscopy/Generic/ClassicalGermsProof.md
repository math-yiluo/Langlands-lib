# Proof of the classical regular coefficient formula

The theorem `classicalGerms` proves `ClassicalGermsStatement` at all of its universe parameters. Both families go through one general reduction, the private lemma `fromPreparation`, which derives `ClassicalGerms μ β chart N P d` from four kinds of input:

* the group, module and measure instances, right invariance of `μ` among them;
* a symmetric, nondegenerate and invariant pairing `β`, a chart at zero sending zero to one, and equivariance on overlaps for every chart satisfying `chart`: whenever $y$ and $g\cdot y$ lie in the source, $e(g\cdot y)=g\,e(y)\,g^{-1}$;
* a quotient orbital distribution at every point of `N`;
* for each $X$ satisfying $P$ and each quotient orbital distribution $R_0$ at $X$, and for each index type, a finite set of regular representatives with $x_{a_0}=X$, all satisfying $P$, an invariant map $χ$ with $χ^{-1}(χ(0))=N$, and a character germ with dimension $d$, regular distribution $R_0$ at $a_0$ and `GermPreparation`.

## The general reduction

Instance search supplies the instance components of `ClassicalGerms`. Regularity of the Haar measure follows from local compactness and second countability, which also give the σ-compactness used by `preparedExpansion`. The pairing, the chart and the quotient distributions are passed on unchanged. For the given $X$ and $R_0$, the representatives, the invariant map, the germ and the equalities $x_{a_0}=X$, $D.\mathrm{dim}=d$ and $D.\mathrm{regular}\,a_0=R_0$ are the ones the preparation provides. `InvariantFiber` is the first component of `GermPreparation`.

Now fix the analytic data and a chart `e` satisfying `chart`. `preparedExpansion` takes the preparation, the identification of $N$ with the fiber of $χ$ through zero, the convergence $t_n\to 0$, equivariance of `e` on overlaps, invariance of the pairing and the assumed implication from `LatticeInvariance` to `LocalHoweBounds`. It returns the coefficients, `AtOne` and the square homogeneity of the regular and lower distributions. For the resulting `GermModel` it also gives `OrbitFiber`, `Orbital`, invariance of the regular orbital distributions, and the implication from `Lattices` to `AtOrbit` at each regular index. The proof keeps `AtOrbit` itself as one half of the final conjunction.

`AtOrbit` has four components: the representative $x_a$ lies outside the support of every other regular distribution and of every lower distribution; `WhittakerLattices` holds at $x_a$; and on each $π_i$ the space of $(U,ξ)$-functionals is at most one-dimensional. With the germ `AtOne` and square homogeneity, these components are the hypotheses of `Tempered.ordinaryCoefficient` at the index $a$. It gives
$$c_{i,a}=\mathbf{1}_{\{\text{the space of }(U,ξ)\text{-functionals on }π_i\text{ is nonzero}\}}$$
for every $i$.

## The two families

For the even orthogonal family over a `PadicField`, `evenPreparation` supplies the instances, the quotient distributions on the nilpotent cone and the preparation at every matrix satisfying the three regularity conditions. The even part of `adjointChart` for the scalar $c$ supplies symmetry, nondegeneracy and invariance of $c\operatorname{tr}(XY)$, an exponential chart and equivariance for every chart given by the matrix exponential. For the quasi-split unitary family in dimension $n+1$, `unitaryPreparation` and the unitary part of `adjointChart` play the same roles. In both applications the three conditions in $P(X)$ are passed to the preparation as separate hypotheses, and `fromPreparation` then gives the statement for the prescribed pairing, chart condition, nilpotent set, regularity condition and dimension.
