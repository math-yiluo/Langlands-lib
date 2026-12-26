# Null zero sets of polynomial functions for additive Haar measures

Module `Langlands.Analysis.Local.HaarPolynomialZeroSet`.

Let $F$ be a nonarchimedean local field and $V$ a finite-dimensional $F$-vector space with its
module topology and Borel σ-algebra.

## `Langlands.Analysis.ae_eval_repr_ne_zero`

For a finite basis $b = (b_i)_{i \in \iota}$ of $V$ and a nonzero polynomial
$p \in F[X_i : i \in \iota]$, the function $v \mapsto p(b^*(v))$ obtained by evaluating $p$ at the
coordinates of $v$ is nonzero almost everywhere for **every** additive Haar measure $\mu$ on $V$:
$$\mu\{v \in V : p(b^*(v)) = 0\} = 0 .$$

*Proof.* Reindex $\iota$ by $\mathrm{Fin}\,n$ and replace $p$ by its renaming, which is still
nonzero and has the same values. The coordinate map $V \to F^n$ is a linear isomorphism, hence a
homeomorphism for the module topologies. Push forward the product $\nu$ of $n$ copies of a Haar
measure of $F$ along its inverse: this is an additive Haar measure $\mu'$ on $V$. By uniqueness
of Haar measures, $\mu$ is a scalar multiple of $\mu'$, hence absolutely continuous with respect
to it. The set where $p(b^*(v)) \neq 0$ is open, so measurable, and its preimage under the
coordinate isomorphism is the set where $p \neq 0$ on $F^n$. That set has full $\nu$-measure by
`Langlands.Analysis.ae_eval_ne_zero` (module `Langlands.Analysis.Local.PolynomialZeroSet`),
applied to the Haar measure of $F$, which is σ-finite and has no atoms.

The topological facts about $V$ (Hausdorff, locally compact, second countable, a topological
group) come from `Langlands.HarmonicAnalysis.t2Space_of_finiteDimensional`,
`locallyCompactSpace_of_finiteDimensional` and `secondCountableTopology_of_finiteDimensional`.
The normed field structure on $F$ used to see that its Haar measure has no atoms is
`Langlands.LocalGalois.localNormedField`, whose topology is the given one.

## `Langlands.Analysis.ae_charpoly_coeff_ne_zero`

Let $M$ be a finite-dimensional $F$-vector space, $\varphi : V \to \mathrm{End}_F(M)$ an
$F$-linear map and $i \in \mathbb N$. If the coefficient of $T^i$ in the characteristic
polynomial of $\varphi(y)$ is nonzero for one $y \in V$, then it is nonzero for almost every
$v \in V$, for every additive Haar measure on $V$.

*Proof.* Along the standard basis of $V$, the coefficient of $T^i$ in $\det(T - \varphi(v))$ is
the evaluation at the coordinates of $v$ of one polynomial, the $i$-th coefficient of Mathlib's
`LinearMap.polyCharpoly` (`LinearMap.polyCharpoly_coeff_eval`). It is a nonzero polynomial
because its value at $y$ is nonzero, and `ae_eval_repr_ne_zero` applies.

Typical uses are $\varphi = \mathrm{ad}$ on a Lie algebra, with $i$ its rank (the singular
locus), and $\varphi$ the restriction of $\mathrm{ad}$ to a subspace such as a Cartan subalgebra.
A subspace of $V$ has the module topology for its subspace topology
(`Langlands.HarmonicAnalysis.UnitConjugation.isModuleTopology_submodule`), and its subspace
σ-algebra is Borel, so both results apply to it as well.
