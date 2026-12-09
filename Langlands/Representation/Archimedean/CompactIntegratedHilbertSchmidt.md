# Square-sum bound for integration over a compact subgroup

`HasCompactTypeMultiplicityBound` states that for each continuous irreducible
matrix type \(\tau\) of a subgroup \(K\), the space of intertwiners from
\(\tau\) to the ambient representation \(\pi|_K\) is finite-dimensional, of
dimension at most \(C\dim\tau\). For a maximal compact subgroup of a real
reductive group this is the multiplicity condition in A. W. Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 10.2,
printed p. 334. The predicate uses only the representation and the subgroup.

Suppose \(K\) is compact with its Borel structure and acts continuously and
isometrically after conjugating \(\pi\) by a bounded complex-linear
equivalence of Hilbert spaces. With Haar probability \(\nu\) on \(K\), let
\(A_f\) be the integrated compact action in this realization. The theorem
`exists_hilbertBasis_compactIntegration_bound` gives a Hilbert basis \(b\)
such that for every continuous compactly supported weight \(f\) and finite
subset \(S\) of its indices,
\[
  \sum_{a\in S}\|A_f b_a\|^2
  \le \max(C,0)\int_K |f(k)|^2\,d\nu(k).
\]

Decompose the isometric action into orthogonal irreducible summands, choose
a representative per type, and transport its orthonormal basis to every
equivalent summand. Intertwiners from the representative to these copies,
composed with the inverse Hilbert-space equivalence, belong to the
intertwiner space for the original action. Evaluating at a fixed basis
vector and applying the equivalence gives an orthonormal family, so the
intertwiners are linearly independent. This bounds the number of copies of
the type by its multiplicity.

Enlarge the finite sum to all basis vectors of the types occurring in it.
The integrated operators intertwine the copies, so each contributes the
same sum of squared matrix entries. For a type of dimension \(d\), multiplying
that sum by \(d\) yields the squared \(L^2(\nu)\) pairings of \(f\) with the
normalized conjugate matrix coefficients. The bound on multiplicities and
Bessel's inequality give the stated estimate. The proof uses Knapp's
compact decomposition and Schur orthogonality, Theorem 1.12(d) and
Corollary 1.10, printed pp. 15–17.
Source ID `knapp-1986-representation-theory-semisimple-groups`, PDF SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
