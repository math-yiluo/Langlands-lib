# Descent of tensors under scalar Frobenius

For an algebraic extension $\Omega/k$ of a finite field and a commutative $k$-algebra $A$, `scalarFrob` acts on $\Omega\otimes_k A$ by arithmetic Frobenius on the first factor. It is semilinear over $\Omega$ and locally periodic. Each scalar belongs to a finite subextension, and periods of summands can be multiplied to give a period of the sum.

The fixed tensors are exactly the elements $1\otimes y$ with $y\in A$. Indeed the image of $k\to\Omega$ is the kernel of $a\mapsto a^{\# k}-a$. Tensoring this exact sequence with $A$ preserves exactness by flatness over the field. The image from $k\otimes_k A$ consists of the stated tensors, as one sees by tensor induction.

If $\Omega$ is also algebraically closed, any nonzero stable ideal contains such a tensor with $y\ne 0$. Apply `PeriodicFrobenius.exists_nonzero_fixed` to the underlying stable $\Omega$-subspace. This descent lemma is intended for geometric components of affine varieties in the twisted point argument for Frobenius comparisons over finite extensions, motivated by Ngô §8.8.3.
