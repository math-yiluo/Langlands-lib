# Stabilizers of the two singular lifts

Consider the ordinary orbital quotient measures of [OrbitalRatios](OrbitalRatios.md)
for the quarter turn and the shear. The subgroups for ordinary conjugation
are `twistedCentralizer` with identity twisting. We compute them in the
height domains, using the convention of Arthur, *A stable trace formula I*,
§1, pp. 17–19, for the example of semisimple descent in the setting of
*A stable trace formula II*, §1, pp. 11–13 and 15.

Write $s$ for the semisimple lift, $u$ for the model shear lift, $\iota$
for the height inclusion and $p=s\iota(u)$ for the ambient lift. The
calculation uses the same structural hypotheses as [ModelSlice](ModelSlice.md).

* `heightInclusion_range` identifies the image of $\iota$ with the whole
  stabilizer of $s$. Commutation holds by construction. Conversely a
  commuting tuple belongs to the local lifts, since the extension is the
  identity. The local centralizers are connected by `TrivialQuotient.connected_at`.
  The rational component group is therefore trivial and every such lift
  belongs to the kernel of the component projection. `LocalDescendant.pointsEquiv`
  supplies a preimage, and [Height](Height.md) places it in the model domain.
* When $S$ contains the essential places, `stabilizer_le_rotation` shows
  that every element fixing $p$ fixes $s$. At each place conjugation
  preserves the Jordan decomposition, so uniqueness of the semisimple
  part in [JordanPart](../JordanPart.md) applies.
* The slice sends $u$ to $p$, intertwines conjugation, and is injective.
  Thus $\iota(g)$ fixes $p$ exactly when $g$ fixes $u$ (`stabilizer_comap`).
  The range calculation gives `stabilizer_map`, and injectivity of
  $\iota$ gives `stabilizerEquiv` with underlying map $\iota$.

The isomorphism concerns stabilizer groups. The calculation uses no
equality of quotient measures.
