# The type 3 sign in the pinned pairing

This implements the movement of the type 3 sign between the explicit
root product and the splitting factor in Kottwitz–Shelstad, *On
splitting invariants and sign conventions in endoscopic transfer*,
§3.5, Proposition 3.5.2(2), p. 9, using the [absolute product](AbsoluteTorusFactor.md)
without the discriminant.

`PinnedTorus.shift` multiplies the inversion product and the torus
cocycle by the same locally constant cocycle in the kernel of the
differential. The torus point, pinning conjugator and Springer lifts
stay fixed. The kernel condition preserves twisted fixedness. To
recover the splitting identity, apply the simply connected inclusion
to the cocycle identity of the new torus coordinate and cancel the
pinning cochain. Regularity uses local constancy of the original
coordinate and the assumption that all locally constant cochains are
regular.

`CorootSystem.shifted` performs this operation with the [type 3 inversion
product](DiagramChange.md). Pairing with the dual cycle introduces the
type 3 correction. The correction has square $1$, so inversion preserves
it. Thus `absolute` writes the absolute product with the corrected
explicit root factors and the inverse pairing of the shifted data.
Neither extended character value changes. `relative` gives the analogous
formula for the [relative constant](DiagramRelative.md), leaving the
leading coefficient and the inverse pairing of the shifted relative
cycle. The Lie splitting cocycle is unchanged.

Both identities use the coroot system and the norm character extensions
of the diagram. They do not identify the Springer lifts of two different
groups.
