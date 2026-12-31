# Existence of compatible measures for even special orthogonal groups

`EvenOrthogonalPlaceMeasureExistenceStatement` in
`Langlands.Global.EvenOrthogonalGroupScheme` states the measure input for
the integral form of Arthur's (2.3.13)–(2.3.14). See J. Arthur,
*The endoscopic classification of representations*, §2.3, p. 82 for
(2.3.7) and p. 85 for the compatibility of the measures, citing Tate
[T1, (3.3)]. The module gives no proof.

Take a number field `K`, `G = evenSO K m d`, two parabolics of weights
`e,e'` for the same cuts and a finite place `u`. Prescribe the local
coordinates and self-dual measure `U` at `u`. At each finite `v ≠ u`
use `A v` with additive character given by the local component of
`x ↦ ψ_K(bx)` for one `b ∈ Kˣ`, with `ψ_K` the standard character
of `𝔸_K/K`. The value `A u` is immaterial.

There exist Borel measures `mu_inf` and `mu_fin` on the archimedean
quotient and the finite quotient away from `u` such that

```
IsPinnedAwayMeasure u A he he' mu_fin ∧
IsFubiniCompatible u U he he' mu_inf mu_fin.
```

The definitions in `EvenOrthogonalPlaceIntertwining` specify the
integral lattice volume, its finite support away from volume one,
translation invariance, finiteness on compact sets and the equality
of nonnegative integrals with the global normalization.

Arthur's construction uses compatible characters at all places.
The slight generalization allowing an arbitrary self-dual measure at
`u` uses that changing the local invariant measure multiplies it by
a positive scalar. One can divide the measure at infinity by the same
scalar. In particular the assertion does not prescribe its separate
archimedean factors.

The integral lattice is measured in the global coordinates. Changing
the local discriminant by a square has to be accompanied by the change
of coordinates in `finitePlaceEmbedding`. In the nonsplit case the
two root coordinates meeting the binary plane occur together. For a
pair in the positive direction the coordinate change has determinant
of absolute value `|a|`, while the two factors `|4d_v|^{-1/4}`
together change by `|a|⁻¹`. Both changes invert in the opposite
direction. In the split case the scaling carries the two isotropic
lines to the corresponding lines, up to interchange. Thus the
integrality condition concerns the transported coordinates even when
the local representative varies with the place. At almost every
place `2` and `d` are units, the character has conductor the ring
of integers and the integral root coordinates have volume one.
