# Topological charts for finite algebra unit groups

Let `b` be a finite basis of a `k`-algebra `A` over a field `k`. For a
commutative `k`-algebra `B`, the point scheme `FiniteAlgebraUnits.groupScheme b`
has coefficient points identified with `(B ⊗[k] A)ˣ`. The module evaluates the
basis coordinates of the associated unit as values of regular functions.

`affinePointsEquiv_symm_eq_map_of` identifies the point of a tensor unit with the
spectrum map of its coefficient homomorphism. Naturality of `Scheme.ΓSpecIso`
then computes the value of a regular function. Applying this to the image of a
coordinate variable gives `repr_affinePointsEquiv`.

Suppose `B` is a topological ring and `C` is a finite `B`-algebra with its
module topology. For a `B`-algebra equivalence `s` from `B ⊗[k] A` to `C`,
`pointChart` sends the associated unit through `s`. The image of a point in `C`
is the sum of the basis images weighted by the regular coordinate values. This
sum is continuous, and composition with inversion gives continuity of the inverse
value. The pair of these maps gives continuity into `Cˣ`.

`pointChartHomeomorph` assumes that `B` is nontrivial, Hausdorff, locally compact
and second countable, and that `C` is free over `B`. Basis coordinates identify
`C` homeomorphically with a finite product of copies of `B`. The unit group is
locally compact and Hausdorff by the closed inverse-pair embedding. The actual
affine point group is locally compact and second countable by its finite coordinate
description. The open mapping theorem for topological groups makes the chart open
and provides continuity of its inverse.
