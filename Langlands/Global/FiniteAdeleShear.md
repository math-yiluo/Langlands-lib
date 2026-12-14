# Choosing an invertible shear over the finite adeles

The construction combines the local unit criterion in `FiniteAdeleCoprime`
with the Bézout identity of `ShearDeterminant`. It is an internal step for
moving a Hermitian frame into a chart with an invertible coordinate.

For a finite list of finite adeles over a number field, `FiniteAdeles.patch`
selects one entry separately at each finite place. The result belongs to
the restricted product because the whole list is integral outside a common
finite set.

Given a relation $\sum_j b_j x_j=1$, `FiniteAdeles.exists_unit_patch`
produces such a selection of the $x_j$ that is a unit. At each place the
ultrametric inequality gives a summand $b_j x_j$ of multiplicative valuation
at least one. In particular $x_j$ is nonzero there. At places where every
$b_j$ is integral, this also makes the inverse of the selected $x_j$ integral.

For a finite free module over the finite adeles equipped with a rational
algebra structure, `exists_unit_finiteShear` assumes that $T$ is an invertible
endomorphism commuting with $X,Y,Z$ and that $\det X,\det Y$ are coprime.
It produces finite adeles $r,s$ making $Y+rX-r^2 Z/2+sTZ$ invertible.
Apply the selection lemma to the finite list from `exists_shearDet_combination`
and patch both rational parameters with the same indices. The evaluation
maps at finite places and `shearDet_map_congr` identify the determinant
with the selected unit, so the endomorphism is invertible.
