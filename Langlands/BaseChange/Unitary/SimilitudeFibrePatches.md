# Simultaneous deformation of representatives

`SimilitudeFibrePatch` packages the continuous centralizer isomorphisms
at a list of representatives and the properties of their translates over a
regular power shift of the base point. The same list of indices suffices
throughout this family.

`nonempty_similitudeFibrePatch` chooses each comparison once at the original
point. Its equations give `SimilitudeShift` at every parameter. At a regular
shifted base point, apply the comparison there to the inverse parameter and
an arbitrary point of the new fibre. This provides the backward movement
needed by `SimilitudeShift.representatives`. The stabilizer and distinctness
claims use the corresponding transporter lemmas.
