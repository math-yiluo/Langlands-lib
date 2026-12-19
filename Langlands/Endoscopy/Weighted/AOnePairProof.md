# Doubling in split A₁ at every integral depth

`Langlands.Endoscopy.Weighted.AOnePair.aOnePair` proves
[`AOnePairStatement`](AOnePair.md). Let $F$ and $L$ have frames with the
same finite residue field $k$ of odd characteristic. In each field, for
its own uniformizer $\pi$ and any $n\in\mathbb Z$, the proof realizes

$$
\begin{array}{ccc}
\operatorname{point}(\pi^n) & \longmapsto & \operatorname{point}(2\pi^n) \\
\downarrow && \downarrow \\
\bigl[(n,\operatorname{point}(1))\bigr] & \longmapsto & \bigl[(n,\operatorname{point}(2))\bigr].
\end{array}
$$

The vertical arrows record the [toral labels](ToralLabel.md). The bottom
row is common to both fields. By [`FieldFrame.card`](FieldComparison.md),
both residue cardinalities equal $|k|$.

## The two index calculations

Write $f(i)=1\otimes i$ for the map of the weight lattice into its
rationalization. Flatness gives injectivity of $f$. The lemma `pull_double`
computes the rational pullback on $f(i)$ as $f(i+i)$. Thus the two
[character lattices](../../Ngo/Nonstandard/CharacterLattices.md) are
$f(\mathbb Z)$ and $f(2\mathbb Z)$. Pulling both relative indices back
through $f$ gives the indices of $2\mathbb Z$ in $\mathbb Z$ and in itself,
respectively $2$ and $1$. The prime $p=\operatorname{char} k$ differs
from $2$, so neither index is divisible by $p$. This proves `GoodPrime`.

The coefficient uses invariant **coroots**. The doubling case of
[`AOne.coefficient`](../Nonstandard/LatticeCoefficientAOneProof.md) gives
`value doubling = 2`. Indeed the action is trivial, the ambient index is
$[\mathbb Z:2\mathbb Z]=2$, and the torus Levi has zero coroot lattice,
so its index in the denominator is $1$.

## Realization in a frame

The element $2$ is nonzero in $k$. If it vanished in either local field,
it would vanish in its ring of integers and hence also in $k$ by reduction.
This supplies `ToralUnits` in all three fields. For any of them,
[`toralTransport_eval`](PairedToralLabelProof.md) and `pull_double` give

$$
  (\operatorname{toralTransport}(\operatorname{point}(x)))(i)
  =(i+i)\cdot x=i\cdot(2x).
$$

Thus transport takes `point x` to `point (2 * x)`. Applying this in $k$
at $x=1$ proves the bottom arrow since `transportLabel` preserves depth.

For a single frame, `FieldFrame.ord_uniformizer_zpow` gives
$\operatorname{ord}(\pi^n)=n$. In particular $\pi^n$ is nonzero, and the
roots $\pm2$ evaluate nontrivially on $\operatorname{point}(\pi^n)$.
In the [split grading](SplitGrading.md), reduction at depth $n$ first
multiplies by $\pi^{-\lfloor n\rfloor}$. The product with $\pi^n$ is
$1$ in the ring of integers even for negative $n$. Its residue is $1$,
and additivity extends this computation to every integral weight. The
resulting leading vector $\operatorname{point}(1)$ is nonzero at weight
one and regular on both roots. Hence `remainingRoots` is empty, the zero
projection satisfies `ToralProjection`, and the empty tail closes `ToralSteps`.

Finally [`pairedToralLabel`](PairedToralLabelProof.md) transports this
one-term label to the doubled point. The proof applies this construction
separately to the two frames, so no identification of $F$ with $L$ is needed.
