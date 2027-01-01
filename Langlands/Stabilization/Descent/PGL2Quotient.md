# Split projective coordinates for the involution

`PGL2QuotientStatement` specifies the ambient scheme in the split example of
central extension descent (Mœglin–Waldspurger, vol. 2, VII.1.11, pp. 770–772,
and VII.5.8, pp. 827–830). The choice of group and the field coordinate
assertion are internal to the example.

`GLscheme` is the general linear group scheme of degree two over $\mathbb Q$.
The statement asks for existence of its adjoint quotient and, for **every** such
quotient $q$ with target $G$, a split maximal torus, quasi-splitness, and
multiplicative coordinates over each field $k/\mathbb Q$. The coordinate map
on $G(k)$ must send the image of every invertible matrix to its class in
Mathlib's projective linear group. Thus it is pinned down by the map on matrices.
`point q` maps the rational lift $M$ of `PGL2Involution` into the scheme quotient.
It does not depend on choices of field coordinates.

The mathematical ingredients are the connected reductivity of the general
linear group, the adjoint quotient by its scalar centre, and descent of the
diagonal torus and triangular Borel. The image of the diagonal is split with
coordinate the ratio of its entries. For field points surjectivity requires an
additional argument. A fibre of the scalar quotient above a rational point is a
multiplicative-group torsor, trivial over a field by Hilbert 90. This explains
the restriction to fields in the coordinate assertion. The scheme quotient
itself uses `IsAdjointQuotient`, with its full kernel and quotient conditions.
