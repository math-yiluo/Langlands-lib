# An irreducible constituent of finite-index Hilbert induction

On the subgroup, each coordinate of `finiteIndexInducedAction` is a
conjugate of the original action by a coset representative. In particular,
each coordinate is irreducible. Fix a unit vector in the inducing space.
Schur's lemma and `boundedIntertwinerEvaluationIsometry` bound the norm of
any operator commuting with the subgroup action by the sum of the norms
of its values on the copies of that unit vector in the coset coordinates.

Orthogonal projections onto an increasing sequence of closed invariant
subspaces converge pointwise. In `not_strictMono_restrict_finiteIndexInducedAction`,
the norm bound applied to the differences
of consecutive projections shows that these differences tend to zero in
operator norm. Each strict inclusion would give a nonzero vector in the
larger subspace orthogonal to the smaller one. The difference of
projections equals the identity on that vector, so it has norm at least one.
The chain condition for the full induced action follows because each
subspace invariant under the full group is invariant under the inducing subgroup.

Taking orthogonal complements rules out a strictly decreasing infinite
sequence. Thus there is a minimal nonzero closed invariant subspace of
the induced action. Its closed invariant subspaces are also closed in
the induced Hilbert space, so minimality proves its irreducibility.
