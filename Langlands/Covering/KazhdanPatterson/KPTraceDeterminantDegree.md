# Separating central translates by the determinant

`kpTraceDeterminantDegree` is the determinant of an invertible matrix over
a valued field $F$, taken modulo the integral units. On a central extension
we compose this map with the projection. This gives the degree needed in
`kpTraceInsert.doubleCoset` for the two integral levels in the spherical
comparison.

For positive rank $r$, `kpTraceCentralKernel.linear` gives the required
kernel condition on $\mathrm{GL}_r(F)$ for any scalar character. The
determinant of an integral invertible matrix is a unit. If the degree of a
scalar $aI$ is trivial, then $a^r$ is a unit, so $a$ is a unit and $aI$
belongs to the level. The proof uses the integral determinant and scalar
lemmas of `KPIntegralUnitNormalization`.

`kpTraceCentralKernel.cover` treats a central extension by the $n$th roots
of unity, with a splitting on the integral subgroup. Assume a character of
the full centre restricts to a faithful character on the kernel and is
trivial on the intersection of the centre with the split level. Given a
central element $z$ of trivial degree and character, its projection is a
scalar and hence integral by the preceding argument. Write $k$ for that
projection and $s(k)$ for its split lift. Then $w=z s(k)^{-1}$ lies in the
central kernel of the projection. Since $w^{-1}z=s(k)$ is central and in
the split level, its character is trivial. Thus $w$ also has trivial
character, and faithfulness gives $w=1$. This puts $z$ itself in the split
level.
