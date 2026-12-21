# Smooth presentations of the neutral groups of a norm

Let a finite group $G$ act on a smooth affine commutative group $K$ with
geometrically connected fibers over a scheme $S$. Write $W$ for a group
with coordinates identifying it with $K^G$ as a product indexed by $G$,
$F$ for the fixed subgroup of $K$, and $H$ for the full kernel of the
norm $K \to F$. Assume the order of $G$ is invertible in the ring of
global functions of $S$.

`PowerCoordinates.neutralNorm` constructs a `NeutralNorm` with smooth
fppf quotient maps

$$K \longrightarrow F^0,\qquad W \longrightarrow H^0.$$

Their composites with the inclusions of the neutral groups are the norm
and the sum of the differences $g-1$ with codomain restricted to $H$.
The first quotient has kernel $H$. The second has the kernel of the map
$W \to H$. The inclusion `inc` of $F^0$ in $K$ is a monomorphism on
the underlying schemes over $S$.

The proof transfers the hypotheses on $K$ to $W$ by `GroupPowers`.
`SmoothNorm` gives smoothness of $F$, $H$ and the two homomorphisms to
them. `NeutralModel` then factors each through the neutral open of its
target and proves the quotient property. Over a base of dimension at
most one, connected fibers of either target over a nonempty open give
`NeutralInclusion` for its neutral group.

This construction isolates the group scheme calculation for the norm
presentation in Ngô, *Fibration de Hitchin et endoscopie*, Lemma 6.6,
which underlies the coinvariant formula in *Le lemme fondamental pour
les algèbres de Lie*, Proposition 4.10.3. It makes no assertion of
surjectivity on torsors over a curve.
