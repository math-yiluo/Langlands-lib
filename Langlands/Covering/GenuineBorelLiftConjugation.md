# Conjugation of the unitriangular lift on a Weyl plus subgroup

For a permutation `v`, `weylPlusConjugate` conjugates an element of
`WeylPlus R v` by its permutation matrix into the upper unitriangular
group over a commutative ring `R`. Over a number field's adeles, a lift
of the permutation from the rational splitting intertwines the
homomorphic lifts of these two maps on the plus subgroup. The projection
has central kernel killed by a positive integer `n`.

The `n`-th power on the whole upper unitriangular group has a root for
every element. If the power has zeros outside a transitive pattern, so
does the root. Induct on the entry gap. At a forbidden position, all
cross terms in the power expansion vanish by the smaller-gap induction
and transitivity, so the power entry is the root entry multiplied by
`n`. The scalar `n` is a unit in the adele ring. Thus the power map is
surjective on the plus subgroup. The two homomorphisms have the same
projection and agree on powers by centrality and the kernel exponent.
This proves their equality.
