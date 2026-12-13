# Weyl action at a real Cartan wall

Knapp, *Representation Theory of Semisimple Groups* (1986), proof of
Theorem 12.6, printed pp. 434–436, uses Weyl reflections in real roots
in the exponent estimates applied again in Theorem 12.26(a), p. 462.
The following algebraic facts implement the reflection and pairing steps
in exponential chart coordinates.

For a real root $α$ and a real root triple $P$, `sliceCoroot` is the
chart image of its coroot. The complexifications of the two opposite
root vectors have the required weights and bracket, and $α$ takes
value two on the coroot. Transport to chart coordinates therefore gives
a normalized coroot and a Weyl group element acting by
$ν ↦ ν - ν(P^∨) α$, where $P^∨$ denotes `sliceCoroot` and the root
on the right is extended complex linearly.

`splitNormal` is half the original coroot in the split subspace. The real
part of a weight restricted to this subspace (`sliceSplitRate`) takes
half the real coroot evaluation there. Under reflection its value at $X$
changes by subtracting twice that normal rate times the real root value
at $X$. For weights real and nonzero on normalized coroots the normal
rate is nonzero.

`sliceWallWeight` restricts the complex exponent to the kernel of the
real part of the root on the full real Cartan. For two Weyl translates
of a weight real and nonzero on all normalized coroots, these restrictions
agree exactly for identical or reflected indices (`sliceWallWeight_eq_iff`).
Indeed, subtracting the normal component of each argument shows the two
weights differ by a real multiple of the root, first on the real Cartan
and then by complexification. Evaluation at the coroot gives a real
linear functional nonzero on the root. The finite orbit line lemma in
`CartanOrbitWall` and injectivity give the two possible indices, since
reflection supplies a distinct point on the line. Conversely the root
vanishes on the wall by reality, so reflection preserves the restriction.
