# Highest weights over a closed chamber

Let $H$ be an abelian subalgebra of a complex Lie algebra $Q$ and
$X,Y\in H$. A weight in `HasWeight` is realized by a nonzero simultaneous
eigenvector. For finite dimensional representations,
`weight_of_eigenvalue` applies Lie's theorem to the $H$-stable eigenspace
of $X$ to realize a given eigenvalue as the value of a weight.

Assume a weight basis for $Q$ in which every root positive at $Y$ is
nonnegative at $X$, comparing real parts. Given an eigenvalue of $X$,
`highest_at_top` supplies a highest vector for $Y$ whose weight has
maximal real value at $X$ among all eigenvalues. Choose a weight
realizing this maximum and break ties by maximizing the real value at
$Y$. The latter choice exists since the possible values lie in the
finite spectrum of $Y$. A positive root vector acting nontrivially
would give another weight by `eigenvalue_shift`. Its real value at $X$
cannot decrease, and that at $Y$ must increase, which is impossible.

For a locally finite representation, a split Cartan in finite dimensional
$Q$ and real regular $Y$, `central_eigenvalue_le` starts with a nonzero
eigenvector for $X$ on a prescribed central eigenspace. Intersect a finite
dimensional invariant space containing it with that central eigenspace,
then apply the preceding result there. The highest weight bounds the
original eigenvalue in real part at $X$ and its shift gives the
prescribed central character by `IsHighest.mem_centralSpace`.
