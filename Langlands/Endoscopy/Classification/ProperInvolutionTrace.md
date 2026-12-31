# One trace sum for a finite set of involutions

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3, §1.10, pp. 29–32) introduce the normalizer associated to a Levi and the normalized self-intertwining operators. The proof of Lemma 6.2.1 (pp. 104–105) uses multiplicativity to reduce to generators, including reflections and permutations. For applications to these relations we derive the following refinement of [compact detection](CompactDetection.md). The trace calculation is elementary and allows arbitrarily repeated representations.

Let $s$ be a finite set in a group $H$ with $h^2=1$ for each $h\in s$. For a finite family of finite-dimensional complex representations $\tau_j$, `involution_sum_iff` proves that

$$
  \sum_{h\in s}\left(\sum_j\operatorname{tr}(1_{V_j}) -
      \sum_j\operatorname{tr}(\tau_j(h))\right)=0
  \quad\Longleftrightarrow\quad
  \forall h\in s,\ \forall j,\ \tau_j(h)=1.
$$

Indeed, `minusProjection` sends an involution $T$ to the idempotent $(1-T)/2$. Its trace is the dimension of its range. Thus half the sum is a sum of natural numbers, which vanishes exactly when every projection has rank zero. No commutation among the involutions is needed.

Now suppose the $V_j$ carry admissible smooth representations $\rho_j$ of a totally disconnected locally compact Hausdorff group $G$ and commuting actions $\tau_j$ of $H$. For a compact open $K$, `total` sums the twisted distributions for $\tau_j(h)$ on the mass-one indicator of $K$. By `trace_indicator` this is the total trace on $V_j^K$. Hence `total_iff` identifies vanishing of the same difference sum with trivial action of the specified elements on every fixed space.

`total_iff_at_depth` yields a compact open $K$ inside any given open subgroup such that, for every compact open $L\le K$, the scalar test at $L$ detects triviality on the entire family of spaces. If the action fails the desired identities, take one vector moved by one of the elements and put $K$ inside its open stabilizer in $G$. This proof gives existence of a depth for the given actions, with no numerical bound.
