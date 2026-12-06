# Generation by diagonal reflections and scalars

The coordinate diagonal reflection at \(j\) has entry \(-1\)
at \(j\) and entry \(1\) elsewhere. Conjugation by this reflection
sends the transvection \(T_{ij}(a)\) to \(T_{ij}(-a)\) when \(i\ne j\).
Multiplying the reflection by its conjugate under \(T_{ij}(-a/2)\)
therefore gives \(T_{ij}(a)\).

A subgroup containing all conjugates of all coordinate reflections
contains the determinant-one subgroup by the generation theorem
for split special linear groups. For positive dimension \(n\),
take an \(n\)-th root of the determinant of an invertible complex
matrix. Dividing by the corresponding scalar matrix gives
determinant one. This proves generation of the complex general
linear group by the conjugates and the scalars.

The calculation uses the diagonal-transvection conjugation formula
and `Langlands.GroupScheme.SpecialLinear.Root.eq_top_of_transvections`.
