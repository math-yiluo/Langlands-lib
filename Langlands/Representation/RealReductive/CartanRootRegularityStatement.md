# Root regularity and the adjoint kernel

`CartanRootRegularityStatement` says that if every root of a Cartan subalgebra
is nonzero on \(X\) in that Cartan, then the kernel of \(\operatorname{ad} X\)
on the real Lie algebra is the Cartan itself.

The criterion comes from the Cartan root-space description of the adjoint
action. Each nonzero root contributes the eigenvalue \(\alpha(X)\), and a
joint eigenvector of weight zero centralizes the Cartan. The Cartan is abelian
and self-normalizing, so its centralizer is the Cartan. The statement uses the
roots of `HarishChandraParameter`, which are defined using the complexified
Lie algebra.
