# Entrywise action on a parabolic orbit

Rogawski, *Trace Paley–Wiener theorem in the twisted case* (1988), Lemma 8.1
(printed p. 222), states the geometric lemma with the twisting operator, and
Lemma 8.2 (printed pp. 222–223) uses it. This module verifies the
compatibility of the group and coefficient maps for the block parabolics of
`GL_n`.

Permutation matrices have entries zero and one, so the entrywise action fixes
the chosen Weyl representatives. It commutes with conjugation by these
matrices, preserves the parabolic and unipotent intersections, and commutes
with the section and projection of the target parabolic. The map from the
actual stabilizer to the source Levi is inverse conjugation followed by
projection. Both maps commute with the entrywise actions.

The stabilizer coefficient is pulled back from the source Levi. A linear
intertwiner into its entrywise pullback therefore restricts to an
intertwiner on the stabilizer if the source character is invariant. The
standard source half modulus has this invariance: it is `leviHalfModulus_leviAut`
of the module `Langlands.BaseChange.TwistedCharacter.UnramifiedTraceFamily`,
which this module imports.
