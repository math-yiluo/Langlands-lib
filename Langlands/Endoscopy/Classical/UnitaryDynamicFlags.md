# Unitary flag subgroups by quadratic descent

Let $E/F$ be quadratic with nonidentity automorphism $c$. In the signed
unitary group of either parity, let $\ell$ be a weakly increasing integral
label with $\ell(\bar i)=-\ell(i)$. `SignedUnitary.flag_membership` treats
the cocharacter of weight $-\ell$. On rational points the dynamic parabolic,
centralizer and unipotent subgroup are exactly the intersections with the
upper block parabolic, diagonal block Levi and unipotent radical in
$\mathrm{GL}_d(E)$ for the level sets of $\ell$.

`split_cocharacter` evaluates the base change on test schemes over $E$.
Under the splitting the first projection of $1\otimes r$ is $r$, so the
cocharacter becomes the general linear diagonal cocharacter with unchanged
weights. `parabolic_le` uses this comparison to prove inclusion of the
parabolic functors when the weight order is coarsened. Containment in the
represented subgroup descends along the faithfully flat quasi-compact
projection from $\operatorname{Spec} E$.

For rational points, `extended_mem` reflects membership in any represented
subgroup by the effective epimorphism of tests. `splitPoint_val` identifies
the matrix of the extended point after splitting with its original signed
matrix over $E$, by computing the map on tensor entries. `splitPoint_matrix`
gives the equality in the general linear group. Since `rationalUnitaryEquiv`
identifies rational points with a subgroup of this group, the first matrix
determines the entire rational point (`splitPoint_injective`). The dynamic
subgroups commute with base change and transport under the splitting
isomorphism. `SelfDualBlocks.diagonal_membership` then supplies all three
block tests, including the orientation of the parabolic.
