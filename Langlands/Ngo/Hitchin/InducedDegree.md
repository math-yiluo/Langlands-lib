# Degree for induced units on a smooth integral cover

Let $Z$ be a smooth proper integral curve over an algebraically closed
field $k$. `Multidegree.integralDegree` identifies `lineComponents Z`
additively with $\mathbb Z$. On a line bundle this is `Curve.degree`.

For any automorphism $i$ over $k$, `chartClass` on the whole of $Z$
identifies all the closed point ideals with a single class of degree $-1$
in the coordinate computed by pulling back along $i$. Such ideals generate
the Picard group by `Multidegree.generated`, hence their images generate
`lineComponents Z`. Sending $n$ to $-n$ times this class inverts the degree
coordinate. Agreement on these same generators identifies the coordinates
for $i$ and the identity. This proves `integralDegree_pull`.

Let $p:Z\to Y$ be finite, flat and locally of finite presentation over $k$,
and let $J$ be a smooth affine commutative group scheme over $Y$ equipped
with `E : UnitRestriction p.left J`. Thus $J$ represents the units of the
cover on every test scheme. `E.degree p` composes the equivalence
`UnitRestriction.components` with `integralDegree`, using the equivalences
of torsors and frames from `unitTorsorStatement` and `GmFrame.gmFrameEquivalence`.

For $i$ an automorphism above $Y$, `E.deckMap i hi` acts on units by
pullback. It compares the group obtained by base change along the identity
of $Y$, using the cartesian square with top arrow $i$, to $J$ through
their points. `UnitTorsorEquivalence.toClass_pull` then identifies extension
of structure group along this morphism with pullback of line classes by $i$.
Consequently `degree_deckMap` gives equality of degrees on all components.

This gives the rank-one induced group calculation used in Ngô,
*Fibration de Hitchin et endoscopie*, Lemma 6.6, in the component formula
of *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3.
The proof works with components defined by connected families.
