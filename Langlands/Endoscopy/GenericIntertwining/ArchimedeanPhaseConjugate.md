# Circle conventions in a complex split chart

This is an internal compatibility lemma for the split rank-one calculation of AGIKMS v3, Theorem 1.8.1 and §2. A complex root coordinate over the real ground field can be replaced by its complex conjugate if the additive character comes from the real field by trace.

`conjugateSL` applies complex conjugation to the matrix entries. It preserves unitarity, fixes the Weyl element and the positive real diagonal, and conjugates the upper parameter. This yields `SplitRadical.conjugated` with the same split generator. Invariance of the real trace under conjugation gives equality of the transported characters, so the new inner cell is generic with the required character relation to the same outer and full cells.

On the unit circle conjugation is inversion. Thus `PhaseChart.opposite` reverses the circle convention while leaving the Weyl lift, the split axis and the two full cells unchanged. Over the reals each norm-one unit equals its inverse. This operation keeps the direction of the wall fixed.
