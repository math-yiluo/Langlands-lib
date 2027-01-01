# Common projections for the returns

`returnSplitting` proves `ReturnSplittingStatement` on the full fixed space. The family to which we apply `ReturnProjections.resolve` consists of every return $B_P(s)=\operatorname{opp}_P(s)J_P(s)$ indexed by a parabolic and a parameter in $S$.

The lemma `separating` constructs enough simultaneous eigenfunctionals. By `test_ext` in `ReturnKernels`, some irreducible test detects any given nonzero vector. Postcompose that test with a linear form nonzero on the image of the vector. The result is an eigenfunctional for every return by `block_scalar` in `StandardReturnProof`, with the scalar allowed to depend on the return. The finite-dimensional interpolation argument in `ReturnProjections` now gives nonzero idempotents that sum to the identity and annihilate each other in pairs. Every return acts by a scalar on each image.

To prove `mixed_commute`, fix a return and the other chamber $P$. By `standardReturn` the return intertwines with a single operator on the space for $P$ through both $J_P(t)$ and $\operatorname{opp}_P(s)$. Moving it through these two maps in succession shows that it commutes with their composite even for different $s,t$ in $S$. The interpolation argument preserves commutation with this composite.

Finally, for a projection $T$, choose a linear form on the endomorphism space taking value one on $T$. Applying it to $B_P(s)T$ recovers the scalar. The form is continuous by finite dimensionality, and `regular_pair` gives continuity and invertibility of the return at each point of $S$. Thus this scalar is continuous on $S$ and cannot vanish there since $T$ is nonzero.
