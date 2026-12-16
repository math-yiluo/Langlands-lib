# Affine rank along a trait

`ChevalleyRankDvrSpecializationStatement` concerns a smooth commutative group
scheme `P` with geometrically connected fibres over the spectrum of a discrete
valuation ring `R`. If its geometric affine rank at the closed point is at
most `n`, the same upper bound holds at the zero prime. Both conditions use
`chevalleyRankLocus` from `ChevalleyRankSemicontinuity`, so each asks for a
geometric point over the indicated prime and a decomposition with the bound.
The ring need not be henselian and its residue field may be imperfect.

This internal statement isolates the implication from the closed point to
the generic point that openness of the affine rank locus would give on a
trait. It is useful in proving openness because
`Langlands.AlgebraicGeometry.nonempty_dvrSpecialization` realizes strict
specializations on locally Noetherian schemes by such pairs of points. A
passage from this implication to openness still needs a way to control the
rank locus near generic points, and a reduction for general bases. This
module only states the implication.
