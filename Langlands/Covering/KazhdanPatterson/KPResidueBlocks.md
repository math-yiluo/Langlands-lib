# Residue field blocks for the adjusted commutator

Let $R$ be a finite-dimensional reduced commutative algebra over $F$ and
$\rho:R\to M_r(F)$ an algebra homomorphism. For a maximal ideal $m$ let
`kpResidueUnit m` be the unit homomorphism induced by reduction modulo $m$.
The goal is to describe commutators in the image of $R^\times$ even when
several blocks have identical characters.

`exists_kpResidueBlocks` gives a single conjugation and a list of residue
fields $R/m_i$ such that every $\rho(u)$ for $u\in R^\times$ becomes the
block diagonal matrix of multiplication by the images of $u$ in those fields.
The list may have repetitions. To construct it, use $\rho$ to make $F^r$
an $R$-module. A reduced Artinian ring is semisimple. Mathlib's finite
simple module decomposition and the realization of each simple module as a
quotient by a maximal ideal give an $R$-linear identification with a product
of fields. Restriction of scalars gives the corresponding $F$-linear map.
The change from the standard basis to the combined field bases gives the
conjugation. The proof checks the diagonal and off-diagonal entries separately.

For positive rank `KPCommutatorData.adjusted_residues` now follows from
conjugacy invariance on commuting pairs and the block formula. The adjusted
commutator of $\rho(u)$ and $\rho(v)$ is the product of the field pairings
of their residues, once per occurrence. There are at most $r$ occurrences,
and equality of the residues on this list suffices for equality of the
matrices. This formulation permits a nonfaithful action, as can arise from
evaluating the characteristic polynomial algebra at a matrix.
