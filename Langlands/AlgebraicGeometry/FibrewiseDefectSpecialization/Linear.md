# Fixed vectors along a valuation comparison

`DefectSpecialization.diagonal_le` is the linear algebra step of specialization
for the equivariant normalization defect. Let $M$ be finite free over a
valuation domain $R$. Suppose extension to a flat field $K$ identifies $M_K$
with $N$, and extension to another field $F$ embeds $M_F$ into a finite
vector space $W$. The maps intertwine families of operators indexed by a
finite group $G$. Tensor each module with the dual of the scalar extension
of the same finite free integral lattice with $G$-action. Then the dimension
of the fixed space for $N$ is at most that for $W$.

The simultaneous difference map $d$ has components $a_g-1$. Its image is
finite and torsion free, hence flat over the valuation domain and free by
locality. The factorization through this image remains surjective onto the
extended image module after either scalar extension. The second arrow stays
injective over $K$. Thus the rank of $d_F$ is at most the rank of $d_K$.
Rank-nullity proves `kernel_le`.

`compare_kernel` uses commutation of tensor product with finite products to
identify membership in the extended map's kernel with fixedness of the
comparison image. The kernel maps injectively into the fixed space and
surjectively when the whole comparison is surjective. This proves `fixed_le`.
Finally `tensor_comparison` uses the dual base change isomorphism as in
`Defect.diagonal_rank`. Evaluating on $1\otimes l$ gives the contragredient
action, and tensoring over a field preserves the injection. The argument
works in every characteristic.
