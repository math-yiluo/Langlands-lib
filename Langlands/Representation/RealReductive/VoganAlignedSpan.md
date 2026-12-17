# Top eigenspaces from aligned translates

`lowerSpectrum T t` is the sum of eigenspaces of $T$ at eigenvalues of real part strictly below $t$. Independence of eigenspaces makes it disjoint from any eigenspace at real part $t$.

Let $W$ be a nonzero Lie-stable subspace of an irreducible compact type and let $D$ be an imaginary compact direction. `eq_top_of_aligned` says that translates $k^{-1}W$ with $D$ and $\operatorname{Ad}(k)D$ aligned span the entire compact type. For any $g$, the set of $k$ with $kgW\subseteq W$ is closed, contains $g^{-1}$, and is stable under left multiplication by compact one-parameter subgroups by `oneParameter_mem_preservers`. Trace maximization in `VoganCompactAlignment` produces an aligned $k$ in this set. Then $gW\subseteq k^{-1}W$. Group irreducibility gives the assertion by intersecting all inverse images of a subspace containing the aligned translates.

`eigenspace_eq_of_aligned` applies this to a candidate top subspace $U$ at eigenvalue $z$. Assume that the stabilizer of $D$ preserves $U$, that $W$ lies in $U$ plus the lower spectrum of $D$, and that every distinct aligned translate of $D$ has $W$ in its lower spectrum at $\operatorname{Re}z$. Covariance carries all the relevant translates of $W$ into $U$ plus the lower spectrum of $D$. By the spanning result and disjointness, $U$ is the whole eigenspace at $z$.
