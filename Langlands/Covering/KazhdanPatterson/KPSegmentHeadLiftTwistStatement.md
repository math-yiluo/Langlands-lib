# Real twists of lifts to segment heads

`KPSegmentHeadLiftTwistStatement` isolates the real twist assertion of
`KPCuspidalLiftExponentStatement` at rank `Δ.degree`. It states that if a
smooth genuine representation lifts by `IsKPCharacterLift` to one head of
`Δ`, then its real determinant twist by `t` lifts to every head of
`Δ.twist (n * t)`. Both linear representations have rank `Δ.degree`.

This is a derived formulation of the identity used in the proof of
Proposition 3.14 (3) of J. Zou, *Local metaplectic correspondence and
applications*, Math. Z. 305 (2023), article 43, p. 17 of 33
(`zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`).
Zou uses the reducibility exponent of a cuspidal representation. The
formulation here allows any real exponent, any nonarchimedean local field
with `n` nonzero in the field, any central cocycle `K`, any bimultiplicative
pairing `H` with values in the `n`-th roots of unity and any integer `c`.
It only assumes the character relation for the original pair. The reason
for this generality is that `projection_kpTwistedStarMap` puts the star
lift of `x` over `x^n` for all these data, and every term in the character
sum comes from an element with the same `n`-th power. The determinant
factor in the twisted character relation therefore agrees on both sides.
This file states the implication.
