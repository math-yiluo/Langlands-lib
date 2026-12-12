# Product of selected simple continuations

`kpAdjacentSelectedProduct` expresses the selected part of a simple intertwining integral as a product of local continuations. Its input is a finite tensor expansion of the section on the selected places, with normalized factors at the other places. Each selected continuation satisfies the cleared local Tate identity on the right half-plane and is holomorphic on the adjacent strip.

The proof applies `kpSetIntegralAdjacentSelectedTensor` to integrate the tensor expansion. It reindexes the product of reciprocal local factors as the complementary denominator, with separate real, complex and selected finite contributions. Multiplying the cleared local identities and summing over the tensor terms preserves the same denominator. Its shifted value is nonzero in the right half-plane by the norm of the Hecke character, so division gives the complementary denominator ratio. The finite sum of products is holomorphic on the adjacent strip.
