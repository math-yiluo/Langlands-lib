# Restriction of invariants to the split principal slice

This is the coordinate ring argument for the slice in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.2, Lemma 1.2.1 and (1.2.2), p. 9. `sliceMap_bijective` assumes the graded Borel decomposition, homogeneous toral polynomiality and the toral Jacobian formula. For a split pinning in good characteristic and a Chevalley restriction isomorphism, it finds a basis $c$ of the principal centralizer for which
$$
P\longmapsto P\left(f+\sum_j X_jc_j\right)
$$
is a bijective algebra homomorphism from the adjoint invariants to the polynomial ring in the full character rank. Here $f$ is `principalMinus p`.

The split torus identifies both integral lattices with finite free modules. Choose a character basis and homogeneous toral generators of degrees $d_i$. Pull the generators back along the Chevalley isomorphism to invariant functions $P_i$. The vectors from `toral_directions` realize toral restriction by evaluation. This evaluation is injective on invariants by the given isomorphism. In the chosen coordinates the restrictions are the homogeneous generators, so `invariant_scale` applies to the $P_i$.

The toral Jacobian formula gives a nonzero Jacobian and the degree count in `degree_count`. The centralizer basis from `centralizer_basis` has nonnegative heights $h_j$. Both $2\sum_i(d_i-1)$ and $2\sum_jh_j$ count all roots. Positivity of $d_i$ gives $\sum_i d_i=\sum_j(h_j+1)$.

In `sliceMap_of_generators`, adjoin auxiliary toral variables $Y$ to the slice variables $X$. The polynomials `mixed` for the $P_i$ have weights $h_j+1$ on the first block and $1$ on the second by `family_homogeneous`. The same lemma gives the required homogeneity after setting $Y=0$. By `mixed_det`, the first-block partial determinant is nonzero at $(0,Y)$. The weight sum now allows `bijective_of_partial_det` to prove bijectivity for substitution by the polynomials at $(X,0)$. This substitution is the composite of the chosen polynomial presentation of the invariants with `sliceMap`. Cancelling the presentation gives the desired bijection.
