# Enlargements admitting lifts of both points

When comparing absolute factors as in Mœglin–Waldspurger I.6.3(13),
extra coordinates may be needed to express the Weyl action even on
rows with no character to evaluate. This module gives a criterion for
adjoining such coordinates to both complexes.

For a representative $(u,v)$ on the original complex, a
`TorusEnlargement.PointLift` consists of an auxiliary point $a$ such that
$(v,a)$ satisfies the point equation with $u$ unchanged. The resulting
cochain must be admissible after clearing the auxiliary point by the
boundary of $(1,a^{-1})$. At $g$ its value then has first coordinate
$u_g/\mathrm{left}_g(a)$ and second coordinate $\mathrm{right}_g(v)$.

Given such lifts on **both** sides, `PointLift.pair` identifies the
original pairing with that of the reduced representatives. It lifts the
geometric point, moves the inclusion across the pairing by naturality,
and uses that dropping the auxiliary dual point recovers the original
dual cochain in the cochain extension. The two boundary changes leave the
answer unchanged. This uses only the two adjunctions associated with the
[enlargements](TorusEnlargement.md).

`Specialization.pair_lifts` applies [Weyl specialization](WeylSpecialization.md)
to the enlarged pair. It requires boundary witnesses for the enlarged
representatives and returns the value on the original pair.
