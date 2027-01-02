# The full fixed group of a pinned automorphism

`Langlands.Stabilization.Descent.ParticularDual.adjointFixed` proves
[`AdjointFixedStatement`](ParticularFixed.md). Let $i:C\hookrightarrow G$
be any closed representative of the fixed subgroup of the pinned
finite-order automorphism $\theta$ on all test schemes over $\mathbb C$.
Write $H=C^\circ$ and $j:H\hookrightarrow G$ for the composite inclusion.
We show that every fixed complex point belongs to $j(H(\mathbb C))$.

## Reduction to the pinned torus

The group $C$ is affine since it is closed in $G$. A positive period of
$\theta$ is invertible in $\mathbb C$, so `finiteOrderFixedReductive` gives
smoothness of $C$ and connected reductivity of $H$. Representability on
all tests gives two ways to pass to $H$.

* In `AdjointFixed.lift`, a fixed cocharacter factors through $C$ and then
  through $H$ because $\mathbb G_m$ is connected.
* A vector fixed by $d\theta$ belongs to $\operatorname{Lie}(C)$ by the
  equalizer condition on dual numbers. The lemma
  `lie_eq_range_identityComponent` identifies this subspace with the image
  of $dj$. Thus the underlying dual-number point lifts to $H$.

Let $T$ be the pinned torus. The sum $\lambda=2\rho^\vee$ of the positive
coroots is fixed by $\theta$. It pairs with each root as twice its height,
so it is strictly dominant and regular. Its centralizer in $G$ is $T$ by
`centralizer_comp_eq_range_of_isRegular`.

For a fixed point $x\in G(\mathbb C)$, the conjugate
$\operatorname{Int}(x)\lambda$ is also fixed. In `AdjointFixed.fixed_mem`
we lift both cocharacters to $H$ and apply `TwistedElliptic.pinnedNormalizer`
with $\lambda$ itself as the reference cocharacter. This theorem compares
Borel pairs in $H$ and detects the ambient chamber using the fixed sum of
the pinned simple-root vectors. It gives $y\in H(\mathbb C)$ such that
$$
  t=j(y)^{-1}x\in T(\mathbb C).
$$
Both factors are fixed, so $t$ is fixed as well.

## Removing the torus factor

In `AdjointFixed.torus`, injectivity of the torus inclusion and compatibility
with $\theta$ give fixedness in torus coordinates. The inverse image of
$j(H(\mathbb C))$ in $T(\mathbb C)$ contains the values of every fixed
cocharacter by `AdjointFixed.lift`. Applying `PinnedFixedCocharacters.correct`
to this subgroup gives a point $s$ in it with $t/s$ in the scheme centre of
$G$ on complex points. This correction matches the simple-root values of
$t$ by products of fixed cocharacter values. By `center_carrier_le_center`,
the quotient belongs to the centre of $G(\mathbb C)$, which is trivial by
hypothesis. Hence $t=s$, and $x=j(y)t$ belongs to $j(H(\mathbb C))$.

## From points to the two connectedness assertions

Cancelling the monomorphism $i$ gives surjectivity of $H\to C$ on complex
points. This inclusion is an open immersion, hence flat.
`DominantHom.surjective_of_rational` gives surjectivity on the underlying
spaces over the algebraically closed field. The continuous image of the
connected space of $H$ is therefore all of $C$.

Finally, restrict any algebraic matrix representation $R$ of $G$ along
$i$. Its matrix map on complex points is exactly the composite in the
statement by `MatrixRepresentation.rationalMatrix_restrict`. Apply
`DualModelConstruction.isConnected_range_rationalMatrix` to this restriction
on the smooth connected affine group $C$ to obtain connectedness of the
image in the classical matrix topology.
