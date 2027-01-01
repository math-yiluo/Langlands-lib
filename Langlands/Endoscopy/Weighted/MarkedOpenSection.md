# Evaluating the open Picard frame at a mark

Let $X$ be a smooth separated curve over a perfect field $k$. Use the family
of discs at a finite set of closed points with chosen coordinates, over a
commutative $k$-algebra $R$. Write $U$ for their open complement in the
family. Fix a parameter, the commutative centralizer $J$ (affine, flat and
locally of finite presentation), and the data of `loopPicardEquivalence`
including a reference Higgs pair with sections on the discs, an invariant
map, a stabilizer evaluation and the chosen open in the field space.

`loopOpenSection` is the section of the torsor glued from a tuple $z$ of
local Picard classes induced by the unit section on $U$. The identity
`frameLoops_openSection` says that the local labels of this section are $z$.
Indeed `DiscFrames.glueDisc` compares the original modification with the
framed restriction on each disc. Taking the inverses of these comparisons
and applying the equivalence to the discrete labels gives `frameLabel_glue`.
The identity follows by taking `picardOpenFrame` as the frame coordinates.

For a mark factoring through $j$ into $U$, `loopSection_eq` identifies the
frame used in `markedLoop` with evaluation of `loopOpenSection` along $j$.
This follows from `openFrameEquiv_eval` by projection from the pullback.
For any Picard torsor $B$ with a section $v$ over $U$, `frameLoops_eq_iff`
now supplies an isomorphism from the torsor glued from its labels to $B$
that carries the open section to $v$. Evaluating the isomorphism along $j$
proves `markedLoop_frameLoops` in the rigidified groupoid.

Finally use a parameter obtained from a test $f$ of a parameter scheme with
mark and rigidified Picard representation $Y$. Under the hypotheses of
`markedLoopHom` in `DiscMarkedProduct`, including smooth affine $J$, an
affine flat group locally of finite presentation, affineness of the
invariant map, the gerbe and regular locus assumptions, puncture sections,
a reference frame at the mark and regularity of the disc references,
`markedLoopHom_frameLoops` gives

$$
 \operatorname{markedLoopHom}(\operatorname{frameLoops}(B,v))
 = \operatorname{framedPoint}_{Y,f}(B,v\circ j).
$$

This is the image of the preceding isomorphism by `framedPoint_eq_iff`,
using `markedLoopHom_apply`. The formula expresses gluing in terms of an
open section, which can be transported under changes of the test.
