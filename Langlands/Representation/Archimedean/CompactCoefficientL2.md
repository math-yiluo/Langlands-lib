# Orthonormal compact matrix coefficients

`compactContinuousToL2` sends a continuous complex function on a compact
topological group with its Borel structure to its class in Haar probability
\(L^2\). Its squared norm is the integral of the squared absolute value.

For an action \(\rho\) on a complex inner-product space with continuous orbit
maps, `compactConjCoefficientL2` represents the function
\(k \mapsto \sqrt{d}\,\langle \rho(k)v,u\rangle\), using the convention that
the inner product is linear in its second variable. When \(u,v\) are
vectors in a chosen orthonormal basis of a \(d\)-dimensional invariant summand, these are
normalized conjugates of the usual matrix coefficients.

For pairwise unitarily inequivalent, finite-dimensional irreducible
summands of a unitary Hilbert action, `orthonormal_compactConjCoefficientL2`
uses all ordered pairs of vectors in the chosen orthonormal basis of
each summand and shows that the resulting conjugate coefficients form
an orthonormal family.
The \(L^2\) inner product becomes an integral of a product of two matrix
coefficients. The distinct-summand Schur formula gives zero for inequivalent
types. Within a summand the restricted action is algebraically irreducible,
so the scalar rank-one average gives a factor \(1/d\) times two basis
inner products. The two factors of \(\sqrt d\) cancel \(1/d\).

This derives the indexed orthonormal family from Schur orthogonality in
A. W. Knapp, *Representation Theory of Semisimple Groups* (1986),
Corollary 1.10, printed pp. 15–16. Source ID
`knapp-1986-representation-theory-semisimple-groups`, PDF SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
