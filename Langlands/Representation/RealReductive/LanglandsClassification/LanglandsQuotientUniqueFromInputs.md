# The largest proper kernel from open-chamber intertwining and the coefficient limit

`langlandsQuotientUniqueFromInputs` takes normalized-induction admissibility,
weak opposite intertwining, and the normalized coefficient limit as premises.
It constructs the largest proper \((\mathfrak g,K)\)-submodule as the
intertwiner's kernel and proves that its quotient is irreducible and equivalent
to every irreducible quotient of the induction. The weak integral pairs
against \(K\cap M\)-finite inducing vectors and uses the Haar measure of the
coefficient limit.

The compact part of the induced action is unitary by left invariance of
Haar measure on \(K\). On the dense subspace of smooth representatives its
norm is the \(L^2(K)\) norm, and continuity extends norm preservation to the
Hilbert completion. The zero Levi factor has full norm-one subgroup because
its continuous real characters extend to the Levi via the zero Levi
projection. Hence tempered inducing data are unitary on the zero Levi.

Let \(L\) be the Hilbert closure of a proper stable subspace of the
Harish-Chandra module. Admissibility recovers the subspace by intersecting
\(L\) with the Harish-Chandra space and makes \(L\) invariant under \(G\).
The orthogonal complement \(L^\perp\) is nonzero and \(K\)-invariant by
compact unitarity. Density of compact-finite vectors and admissibility
provide a nonzero Harish-Chandra vector in \(L^\perp\). Choose a smooth
section \(F_2\) representing it.

Suppose \(F_1\) represents a vector in \(L\) whose image under the intertwiner
has representative \(F'\) with \(F'(k)\ne 0\) for some \(k\in K\). Such a
compact value exists for a nonzero image by covariance and \(G=KP\).
Use \(k^{-1}\cdot F_1\) and \(\ell\cdot F_2\), for \(\ell\in K\), in the
coefficient limit. Each coefficient vanishes by invariance of \(L\) and
\(L^\perp\) under the respective actions. The value \((\ell\cdot F_2)(1)\)
is \(K\cap M\)-finite. Indeed, the compact orbit of the section has finite
span since its embedding into \(L^2(K)\) is injective, by continuity and
full support of Haar measure. Covariance identifies the inducing orbit of
the identity value with evaluations of compact translates.

The scalar integral in the limit pairs \((\ell\cdot F_2)(1)\) with
\(F_1(km^{-1}\bar n)\). The weak intertwining formula and covariance of
\(F'\) identify the limit with the pairing against \(F'(km^{-1})=\sigma(m)F'(k)\).
The orbit of \(F'(k)\) spans a dense subspace by irreducibility of \(\sigma\).
All compact values of \(F_2\) are therefore zero, contradicting the choice of
test vector. Thus every proper stable subspace lies in the kernel.

The quotient construction in `QuotientByLargestProperSubmodule` gives the
irreducible module and the equivalences. The compact and infinitesimal
actions on the smooth \(K\)-finite space are fixed by their compatibility
with the ambient representation. Complex linearity extends the uniqueness
of the differentiated action from the real Lie algebra to its complexification.

The argument follows the cyclicity and quotient steps in Borel and Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition (2000), IV.4.5–4.6, printed p. 85. The scalar integral
uses the compact-finite pairing in Wallach, *Real Reductive Groups I* (1988),
§§5.3.1–5.3.4, printed pp. 144–147.
