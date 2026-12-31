# Counting with the parameter stabilizer

For a parabolic pair $B$ in a real reductive group $M$, a coefficient
$\sigma$ on its zero Levi and natural numbers $d,t$, `B.HasStabilizerCount σ d t`
asks for a normal subgroup $U$ of $M$ containing $M^\circ$ such that

* `B.HasComponentStabilizerBound σ U` holds, so the compact stabilizers
  of a connected discrete series parameter witnessing that condition lie in $U$,
* $(d-1)[U:M^\circ] < t$, with natural subtraction.

## The estimate

Let $H$ be a normal subgroup of finite index in a topological group $G$,
with $H\le U\le G$. Suppose a unitary representation $\pi$ of $G$ splits
as a finite orthogonal sum of $m$ irreducibles. Suppose also that $J$
is an isometric $H$-equivariant embedding into $\pi$ of an $H$-representation
splitting as a finite orthogonal sum of $t$ irreducibles, with the image of
$J$ orthogonal to all its translates by elements outside $U$. All sums here
are Hilbert decompositions by equivariant isometries, counting multiplicities.
Then `card_le_mul_relIndex_of_orthogonalTranslates` gives
\[
  t \le m[U:H].
\]
Indeed, translate the embedded family by one representative $g$ of each left
coset of $U$. The new models are conjugates by $g^{-1}$. Within each coset
orthogonality follows by unitarity, and between cosets it follows from the
hypothesis on $J$. The subfamily estimate of `OrthogonalSubfamilyCount` gives
$[G:U]t\le m[G:H]$. Cancel the positive finite index $[G:U]$.

For $M$ of inner type, a discrete series coefficient $\sigma$ and
`B.HasGeneratingCorootFamily σ (n+1)`, use $H=M^\circ$ and take the
component induction at zero of the chosen constituent. Its connected
coroot family supplies $t=2^{n+1}$ irreducibles by `CayleyConnectedFamily`.
The stabilizer condition supplies $J$ by `CayleyStabilizerCompression`.
Thus any fine sum of length $m$ for the full induction at zero satisfies
$t\le m[U:M^\circ]$, and the strict inequality in `HasStabilizerCount`
forces $d\le m$.

## Coarsening

`RelativeCorootFamily.hasCayleyDecomposition_of_stabilizerCount` applies to
an inducing pair $S$ in a group satisfying `IsConnectedRealPoints`, an
irreducible discrete series $\rho$ of its zero Levi and imaginary exponent
$\nu$. Take a relative family of length $n+1$ with relative parity on
$\rho$, series vector for $\rho$, vanishing of $\nu$ on its coroots and
no single flip in the full group. Let $P$ be a coroot coarsening, $M$ its
zero Levi, $B$ the inner pair there and $\sigma$ the transported coefficient.
Assume either the Levi of $P$ is the full group or `B.HasStabilizerCount σ d t`
for the complex finrank $d$ of the original induction commutant and
$t=2^{n+1}$. Then `S.HasCayleyDecomposition ρ ν` holds.

Choose a compatible chamber of $S$ as in `CayleyGeneratingFamily`. The
generating family comes from `CayleyRelativeGenerating`, and the inner
exponent is zero. Lift the inner fine sum by induction in stages. In the
proper Levi case the estimate above guarantees enough summands because the
chamber change preserves the commutant dimension. Finally transport back
to the original chamber and use the fine sum equivalence.
