# Chart and orbital measures for the two classical groups

This is an internal step in the local coefficient calculation for the generic
packet argument of AGIKMS, Appendix D.1 and D.3. It combines the local Haar
measure calculation in exponential coordinates with the orbit normalization
in `FramedPatch`. In particular, the choice of group measure can precede the
choice of a regular nilpotent orbit.

`ClassicalPatchStatement` works over a nonarchimedean local field of
characteristic zero. It asserts `MatrixOrbitPatch` for the following adjoint
actions, where a nilpotent matrix \(x\) must satisfy \(x^k\ne 0\).

| Group | \(k\) | Rank of \(D(z)=xz-zx\) |
| --- | --- | --- |
| Even special orthogonal group `evenPoints m d` | \(2m\) | \(2m(m+1)\) |
| Unitary group for a nonsquare \(a\), in dimension \(n+1\) | \(n\) | \((n+1)n\) |

Given Haar measures \(\mu\) on the group and \(dY\) on its Lie algebra,
take a chart \(e\) at zero represented by the matrix exponential and sending
zero to the identity. Some \(c>0\) makes \(c\mu\) a Haar measure giving every
conjugate of \(e(V)\) mass \(dY(V)\) for compact open \(V\) in a fixed
neighborhood of zero.

For each such \(x\) the statement supplies the commutator endomorphism \(D\)
with the rank in the table. Take a compact open additive subgroup \(L\),
a quotient orbital distribution \(R\) for \(c\mu\) at \(x\), and injective
linear coordinates \(C\) from a finite coordinate space with additive Haar
measure \(db\) onto the Lie centralizer of \(x\). The ratio
\[
q=\frac{dY(L)}{db(C^{-1}L)}
\]
is nonzero. There is an orbit term at \(x\) of any prescribed complex weight
whose integral is a positive multiple of \(R\), still a quotient orbital
distribution, and satisfies `FrameMass` for \(e,C,db,q\).

This same integral satisfies `OrbitPatch` in the indicated rank on the cells
\(x+t_i B\) with radii `dilationRadius` of \(t_i\). Here \(t_i\) is any
sequence of nonzero scalars tending to zero and \(B\) is any compact open
additive subgroup with \(D^{-1}(sB)=sL+\ker D\) for every nonzero scalar \(s\).
