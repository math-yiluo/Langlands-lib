# Equivariant insertion in a highest weight lift

In the notation of `RealSegmentHighestStep`, let $M_i:W\to V$ be linear maps with
$$
F_{ab}M_i=M_iE_{ab}+\delta_{bi}M_a.
$$
This is `HighestStep.Insertion`. It expresses equivariance for the map from the tensor product with the defining representation given by $e_i\otimes x\mapsto M_i x$. `insertStep` takes the sum $\sum_i M_i y_i$ for the family $y_i$ produced by `step` at $x,\mu,k$.

`highest_insertStep` uses the coordinate equations of `realSegmentHighestStep`. When $x$ is highest of weight $\mu$ and $d_i=\mu_i-\mu_k+k-i-1\ne0$ for $i<k$, the sum satisfies the highest weight equations for $\mu+\epsilon_k$. On each upper triangular unit the two terms cancel after summation. The separate lemma `step_map` shows that the recursion commutes with linear maps intertwining the strictly lower triangular units, since only these units enter the recursion.

## Computing the leading term

`realSegmentHighestInsertion` assumes the bracket relations on $W$, the insertion identity, and both $d_i\ne0$ and $d_i+1\ne0$ for $i<k$. For each $i<k$ assume either $M_i x=0$ or $E_{li}x=0$ for all $l>i$. The conclusion is
$$
\sum_i M_i y_i=c M_k x,\qquad c\ne0.
$$
This applies without a highest weight assumption on $x$. The dichotomy comes from exterior multiplication on a basis monomial. An index already present gives zero on insertion. At an absent index every replacement of that index gives zero.

In the first case $M_i y_j=0$ for $j>i$ by descending induction, since $M_i$ intertwines $E_{lj}$ for $l>j>i$. Thus $M_i E_{li} y_l=-M_l y_l$ for $l>i$. The recursion makes $M_i y_i$ equal to $d_i^{-1}$ times the sum of the later terms. In the second case the brackets propagate $E_{li}y_j=0$ for all $l,j>i$, so $M_i y_i=0$. Finally `sum_recursion` removes the minimum element of an upper interval at a time. The partial sum starts at $M_k x$ and changes only by factors of $1$ or $1+d_i^{-1}$, which are nonzero.
