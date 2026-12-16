# The rational change of basis for a CM period frame

Let $L$ be a quadratic CM field, $M$ a CM extension of $L$, and $Q$ a
`WittQuadratic` for the chosen embedding of $L$. Write $x$ for its integral
generator. Given an $L$-basis $b$ of $M$ indexed by $I$,
`CrystalPeriod.jointFieldBasis b Q` is the rational basis indexed by
$I\sqcup I$ whose two blocks are $b_i$ and $x b_i$. The lemma
`CrystalPeriod.jointFieldBasis_apply` identifies its vectors with
`CrystalPeriod.jointFamily` from `HarrisKottwitzVirtualQuadraticEvaluation`.
Indeed, a rational $x$ would have equal images under the two conjugate
embeddings. The two Witt lifts would then agree, contradicting the fact
that their difference is a unit. This gives the irrationality needed by
`quadraticBasis` in `HarrisKottwitzVirtualLatticeOrder`.

For a virtual CM model with regular period frame $f$, choose any integral
basis $w$ of its complex period lattice indexed by $I\sqcup I$.
`WittQuadratic.BettiOrderStatement` concerns the rational determinant $D$
of the matrix whose columns record $f(b_i)$ and $f(x b_i)$ in the basis
$w$ extended to $\mathbb Q$. If Frobenius moves the chosen embedding of
$L$, the statement asserts that $D\ne 0$ and that the image of $D$ in
the fraction field of the Witt vectors has even `wittOrder`. There is no
integrality hypothesis on $b$.

This is a specialization of `QuadraticLatticeOrderStatement`. Frobenius
swaps the two distinct reduced roots of the quadratic, excluding a root
in the prime field. The integral CM action preserves the period lattice,
and `wittOrder_rational` converts the rational order into the Witt order.
