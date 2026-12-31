# Torsors from adelic transitions

For a diagram of a generic point, discs and punctures, `FrameDiagram.adelic`
is the subgroup of tuples of group sections on the punctures which extend
across the corresponding discs outside a finite set. Restriction respects
the identity, multiplication and inversion, so this condition is preserved
by the group operations.

For a perfect field $k$, take a smooth separated curve $X/k$ with integral
Noetherian geometric curve $Y$. Choose a coordinate at every closed point of
$X$. The diagram `CurveFrame.frames` uses the geometric generic point and
the family discs and punctures over the algebraic closure, indexed by the
closed points of $X$. Let $H$ be an affine flat group scheme locally of
finite presentation over $Y$. Then `CurveFrame.glue` realizes every adelic
transition tuple $a$ by an fppf $H$-torsor with a generic section $p$ and
disc sections $q_x$ satisfying, on each puncture,

$$a_x\cdot q_x=p.$$

The construction derives this adelic form of gluing from Cartier patching.
On one patch `FrameDiagram.glue_patch` applies essential surjectivity of
restriction to the modification for the **inverse** transition, because the
modification writes the disc section in terms of the open section.
`CurveFrame.glue_marked` combines the transitions at a finite set of marked
places by the coproduct property of their punctures and uses the resulting
patch. On each summand the two maps to the open complement agree by
monicity, so the open section can be restricted through the generic point.

Mark precisely the exceptional places for integrality. Each remaining disc
maps to the open complement. If $d_x$ extends $a_x$, act by $d_x^{-1}$ on
the open section restricted to that disc. This gives the desired equation
there too, without imposing triviality of the transition at unmarked places.
