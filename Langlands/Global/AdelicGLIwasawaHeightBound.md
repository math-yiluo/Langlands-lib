# A right-translation height bound for the spherical Iwasawa weight

For any real exponent vector \(s\) on the diagonal of
\(\mathrm{GL}_r(\mathbb A_F)\), the theorem
`exists_iwasawaWeight_mul_le_height_pow` gives \(d\in\mathbb N\) and a
positive constant \(M\) such that

\[
w_s(gh) \le M w_s(g) H(h)^d
\]

for all \(g,h\), where \(H\) is the adelic matrix-and-inverse height.

The local matrix norms bound the norms of every invertible entry.
Taking the products over the places bounds the idelic norm of each
diagonal entry of an upper triangular matrix by its matrix height.
The inverse matrix gives the same bound for the inverse diagonal
entry, since the height is invariant under inversion. Therefore
the product of arbitrary real powers of the diagonal norms is
bounded by the height raised to any natural power at least
\(\sum_i |s_i|\).

In an Iwasawa decomposition \(g=bk\), the spherical weight of \(gh\)
is the product of the weight of \(g\) and the weight of \(kh\).
The matrix height is bounded on the standard compact subgroup.
Factorizing \(kh\) once more bounds the height of its upper
triangular factor by a constant times \(H(h)\), using
submultiplicativity. This gives the stated bound with a single
power of \(H(h)\). In degree zero the weight is the empty product,
and the proof takes \(d=0\).
