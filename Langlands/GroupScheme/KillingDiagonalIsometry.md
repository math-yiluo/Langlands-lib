# Change of orthogonal basis with a radical

`KottwitzHilbert.filled_diagonal_isometry` applies to two orthogonal bases
of the same bilinear form $B$ over a field. It compares the diagonal
quadratic forms obtained by negating the nonzero entries and replacing
each zero entry by $1$, as prescribed by `KottwitzHilbert.coefficient`.

For an orthogonal basis $e$ write $a_i=B(e_i,e_i)$. Pairing $x$ with
$e_i$ gives $a_i x_i$, where $x_i$ are its coordinates. Thus the kernel
of the linear map $x\mapsto B(x,-)$ is supported on the indices with
$a_i=0$. Restriction to these coordinates is an isomorphism from the
kernel to a coordinate space, with inverse given by extension by zero.
This gives a bijection between the two bases' sets of zero indices by
comparing their cardinalities with the dimension of the same kernel.

Use the second basis to compute all nonzero-line coordinates of $x$.
For its zero lines use the first basis' zero-line coordinates transported
along this bijection. The resulting linear map is injective. Indeed,
vanishing of the nonzero-line coordinates implies membership in the
kernel, and vanishing of the remaining coordinates then forces $x=0$.
Equality of dimensions makes the map a linear equivalence. The filled
quadratic form in these coordinates is the sum of the squares of the
transported zero-line coordinates minus $B(x,x)$. The bijection preserves
this sum, giving the claimed isometry.
