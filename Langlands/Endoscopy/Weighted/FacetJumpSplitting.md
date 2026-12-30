# Generating a Lie lattice by relative weight vectors

`IsAdjointCompatible.le_of_weight_vectors` gives a containment test for a nonnegative-depth Lie lattice when $2$ is a unit in the valuation ring. An integral submodule contains the lattice if it contains all its vectors of pure relative weight, including weight zero.

The generation formula `lieFiltration_eq_sup_rootLie` reduces the test to the centralizer image, of weight zero, and the root lattices. The pair-of-weights bound `rootBlockLie_mem_pairWeightSpace` writes each vector from the lattice for $a$ as $X+Y$ of respective weights $a$ and $2a$. When $2a$ is absent, the second weight space is zero since $2a$ is nonzero, as witnessed by a generic cocharacter.

If $2a$ is a root, its coroot $\nu$ pairs to two with $2a$ and hence to one with $a$. Put $t=\nu(-1)$. The centralizer translation of $t$ is killed by two in a real vector space and therefore vanishes. The normalizer action fixes the apartment point, so adjoint compatibility gives stability of the lattice under $t$. Evaluating the cocharacter weight relation at $-1$ gives

$$\operatorname{Ad}(t)(X+Y)=-X+Y.$$

Subtracting this translate from the original vector and dividing by the integral unit $2$ puts $X$ in the lattice. Subtraction also puts $Y$ in the lattice. Applying the test to each summand proves containment.
