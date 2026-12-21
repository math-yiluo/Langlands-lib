# Signed coroot product in the pullback

Use the signed coroot and the positive embeddings of the same
`CorootSystem` that defines the inversion product. `RootMap` gives the
norm characters in the other direction, required to be equivariant and
trivial on the image of the differential. The construction allows an
integer multiplicity on each coroot. In particular, reversing a coroot
can be handled by changing its exponent.

The map `pushCoroot` multiplies the coroot evaluations on the signed torus.
Each factor is equivariant and killed by the differential, by the properties
of the signed orbit map. This gives `coordinates` for the two exact sequences
of `DiagramPullback`. The regularity condition on an enlarged cochain checks
regularity of the first projection and local constancy of the second.
The Galois orbit maps on both the induced and unordered products are locally
constant by finiteness and `RootOrbitUnits.action_lc`. Applying the inclusion
to the defect reduces its local constancy to these two facts. Consequently
`reduce_regular` applies whenever the starting cochain is locally constant.

Suppose the lifted argument projects to the required root value. The term
`left_eq` is then the inverse of the inversion product of `liftData`. The
proof groups the product by root representatives as for `DiagramInversions`.
Outside the support the argument is one. Within it, `defect_at` evaluates
the contribution of every positive embedding. Since reduction divides by
this term, the first component in `reduce_eq` **multiplies** the original
cochain by the inversion product. The second is the defect at the original
point, by invariance of the lifted coordinate. This is the geometric
calculation for the root arguments from Mœglin–Waldspurger I.2.2.
