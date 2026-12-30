# Naturality of reordering on a reflection-fixed ray

This module proves a continuation form of the first naturality square used in AGIKMS, Theorem 6.5.1 (p. 114). The statement concerns two `IntegralData` families on the mixed parameters. It treats the translated series as the source on one side, with two presentations allowed for the target parabolic.

`Series.moveOnRay` cancels the common unit-valued twist at the mark in the intertwining relation and inserts the common twist at each point on the ray. `StandardIntegral.value_natural` proves the identity for values of the two unnormalized Weyl integrals by identifying the lifts and the Borel structures and applying naturality of the integral. `IntegralData.compact_square` then restricts both sides to the compact subgroup. The charts preserve those values, the inverse target change cancels, and the two scalar multiples agree.

`Series.IntegralData.continue_square` intersects the two chambers and applies `square_on_ray` to the resulting identities. It uses fixed twists under the reflection, compatible measures, normalizing scalars equal on the common initial part of the ray, constant inducing changes, two pointwise tests and a common regular clearing denominator at the mark. Only the continued arrows are evaluated at the mark. In particular the proof uses no claim of nonvanishing of the raw integral denominators there.
