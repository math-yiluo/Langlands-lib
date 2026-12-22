# Compact moments of distributions

The reduction by multiplicativity in AGIKMS, arXiv:2410.13504v3, §2.6, pp. 52–53, motivates testing a comparison of smooth representations inside a Weyl integral. The inducing comparison can involve evaluation against a distribution $D$. `boundedMoment` gives bounded tests for this purpose.

Let $\pi$ be a Hilbert representation of a linear real reductive group, admissible for a compact subgroup $K$ with Haar probability measure $\rho$. Let $D$ be a complex linear functional continuous for the topology of all Lie derivatives on the smooth vectors. For every continuous scalar weight $a$ with finite-dimensional left translation span there exists a bounded linear functional $L$ on the Hilbert space satisfying
$$
  L(v) = \int_K a(k)D(\pi(k)v)\,d\rho(k)
$$
for every smooth vector $v$.
`compactMoment` chooses such a functional and `compactMoment_apply` gives its value on smooth vectors.

The proof identifies `HilbertSmooth` with the closed range of its simultaneous derivative coordinates. This range is complete and locally convex, so the continuous weighted compact orbit has a weak integral there. Transport it back to the smooth vectors and apply the empty-word coordinate. Testing by the Hilbert dual identifies that coordinate with the Bochner average $T_a v$. Extend $D$ algebraically from the smooth vectors, then restrict the extension to the range of $T_a$. By `CompactCompression.finite_average` this range is finite-dimensional, so the restriction is continuous. Composing with $T_a$ gives $L$. The weak integral identity with test $D$ gives the required formula. The algebraic extension need not be continuous on the whole Hilbert space.
