# Triangular actions on a slope decomposition

This module gives the additive algebra used to distinguish cosets of a facet fixer. There are finitely many slopes, recorded by `Slices`. Each vector decomposes into its projections, and `Above s` means that all projections below $s$ vanish. An action $g$ is triangular if both $g$ and its inverse send each pure slope to that slope and higher slopes. Write $P_s$ for the projection onto slope $s$.

On pure inputs of slope $s$ use the normalized action

$$U_{g,s}(x)=gP_sg^{-1}x.$$

Its slope-$s$ projection is $x$, and $U_{g,s}(P_sgx)=gx$. Consequently equality of the normalized actions of $g$ and $h$ on this slope implies that $g^{-1}h$ preserves it. For a biadditive pairing which adds slopes, the initial term of a pairing of vectors bounded below by $s$ and $t$ is the pairing of their components at $s$ and $t$. This shows that equivariance of a pairing passes to the normalized actions.

`normalized_coroots` compares the images of a family of commuting elements $H_i$ in slope zero. At the first slope of disagreement, which must be positive, their differences $D_i$ satisfy

$$[D_i,H_j]+[H_i,D_j]=0.$$

This follows by subtracting the two commutation identities and projecting to that slope. The hypotheses on the tests $c_i$ imply that $c_i D_i=0$ forces $c_i D_j=0$ for every $j$, and the tests together detect zero in positive slopes. Thus the two families agree. Finiteness enters through `rigidity`, which chooses the least slope of any difference.

`normalized_eigen` applies the same method to a simultaneous eigenvector for the $H_i$ in a second graded group. Once the images of the $H_i$ agree, an initial difference would be a simultaneous eigenvector with the same eigenvalues at a strictly higher slope. Excluding this possibility gives equality of the normalized images. The integer eigenvalues and the tests needed in the chart application are supplied in `FacetSlopeWeights`.
