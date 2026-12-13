# The last coordinates of primitive covectors

Let $A$ be a commutative bialgebra over a perfect field $k$ of prime characteristic $p$. Write $M(A)$ for its primitive Witt covectors. The space `lastCoordinates` at $i$ consists of the $a\in A$ for which the single-entry covector with entry $a$ lies in $V^i M(A)$. Thus it records the possible entries at position $i$ of covectors killed by $V^{i+1}$. These are ordinary primitive elements. The space is closed under scalars because the twist on Witt scalars induced by $V^i$ is invertible, and single-entry covectors carry the residue field action.

For an injective bialgebra morphism `mem_range_of_injective` detects the image on primitive covectors entry by entry. This follows from `Full.mem_range_map_iff` and injectivity on the tensor square, which allows the primitive identity to descend. Now suppose $A$ is a finite-dimensional cocommutative Hopf algebra. Write $U$ for the image of coordinate Verschiebung. The coordinate recursion places every entry of $Vx$ in $U$, so $Vx$ comes from $M(U)$. By compatibility with Verschiebung, the space at $i+1$ for $A$ embeds in the space at $i$ for $U$.

Let $r_i(A)$ be the dimension of `lastCoordinates` at $i$. If $\xi^{p^n}=0$ for every element $\xi$ of the dual augmentation ideal, `lastCoordinates_bound` proves
$$p^{\sum_{i<n} r_i(A)}\leq \dim_k A,\qquad V^n M(A)=0.$$
This is a consequence of the comparison with $U$ by induction on $n$. At zero the algebra consists of scalars and all entries have counit zero. For the step, `dual_pow_zero_verschiebungImage` reduces the exponent and `primitive_mul_finrank_verschiebungImage_le` accounts for the ordinary primitives at index zero.
