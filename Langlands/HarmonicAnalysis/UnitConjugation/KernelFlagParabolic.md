# The flag algebra and its strict subspace

For \(x\) in a finite-dimensional semisimple algebra \(A\) over a field
of characteristic zero, set \(J_k=\{v\in A:vx^k=0\}\). The algebra
`kernelFlagAlgebra` consists of \(y\) with \(J_k y\subseteq J_k\).
The subspace `kernelFlagStrict` consists of \(y\) with
\(J_{k+1}y\subseteq J_k\). The subspace is a two-sided ideal in
the flag algebra.

Given a splitting by orthogonal idempotents \(e_i\), the two conditions
are the block vanishings \(e_i y e_j=0\) for \(i<j\) and for
\(i\leq j\), respectively. The first assertion of
`kernelFlagParabolic` identifies the strict subspace with the trace
orthogonal of the flag algebra. In one direction, the block conditions
give zero in every diagonal block of a product. In the other,
orthogonality against an allowed block and nondegeneracy of the
trace pairing force the corresponding opposite block to vanish.

The commutator with \(x\) maps the flag algebra onto the strict
subspace. The existing commutator theorem first supplies a preimage
in \(A\). If \(xy-yx\) lowers the flag, induction on \(k\) shows that
\(y\) preserves \(J_k\), so this preimage lies in the flag algebra.

These identities supply the infinitesimal flag data for the nilpotent
orbital measure argument. The trace orthogonal describes the dual of
the quotient by the flag algebra, as in the cotangent construction
associated with the symplectic orbit in Kottwitz, *Harmonic analysis
on reductive p-adic groups and Lie algebras* (2005), §§3.3 and 17.3.
