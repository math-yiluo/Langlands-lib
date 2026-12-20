# Proof for the regular centralizer

`geometricPicardImage` uses `geometricPicard` to choose the commutative
regular centralizer, its cameral comparison and its pullback on the disc.
The characteristic base is affine. Affineness of the centralizer morphism
therefore gives the affine source needed for `auxiliaryArcImage`.

`discArc_regular` and `discArc_discriminant` turn generic regularity into
nonvanishing of the discriminant in disc coordinates. The finite cameral
algebra and the generic comparison isomorphism come from `geometricPicard`.
Applying `auxiliaryArcImage` now gives the group maps independently of any
choice of lift. For each lift the geometric Picard calculation supplies
freeness, monodromy and the dual result. Applying the remaining comparison
to this dual result gives the image formula with the same original group,
parameter, comparison map and lift. This is the auxiliary description in
Ngô, §3.9, pp. 51–52.
