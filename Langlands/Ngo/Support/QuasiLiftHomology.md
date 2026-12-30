# Quasi-lifts on first compact homology

`QuasiLiftHomologyStatement` computes a composite of smooth-trace-normalized
pushforwards. It is derived from the homological normalization in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §7.5.3 and Corollary 7.5.4
(printed pp. 123–124), in the compact image convention of §§7.1.4 and 7.4.

Take ℓ prime and K algebraically closed of prime characteristic distinct
from ℓ. Let G be a smooth proper geometrically connected commutative group
of dimension d over K. Assume that for each ample line bundle on G there
is a trivialization of the twist for which the d-th cup power of its first
Chern class is nonzero. Let P be separated of finite type and smooth of
dimension e over K. Suppose a from G to P followed by q from P to G is
multiplication by a natural number N. Here the power of the identity map
uses pointwise group multiplication.

For any homology pushes u along a and v along q in the sense of
`IsHomologyPush`, the induced linear maps in homological degree one satisfy

\[
 H_1(v) H_1(u)x = N x.
\]

This calculation includes N equal to zero. In the quasi-lift application
N is positive and q is the abelian quotient. The calculation itself uses
only the factorization of multiplication and leaves the existence of a
quasi-lift and the Galois action separate.
