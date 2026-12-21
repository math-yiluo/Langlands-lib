# Semisimple parts and the global elliptic set

The definitions follow James Arthur, *A stable trace formula I. General
expansions*, §1, pp. 12 and 16–19, §2, p. 30, §4, pp. 53 and 56, and §5,
pp. 73–74. They describe the classes underlying the orbital part of a
distribution basis.

## Points

For a component over a characteristic zero field, `Semisimple` and
`Unipotent` test every algebraic matrix representation. In the first
case the matrix acts semisimply over the algebraic closure. In the
second case its difference from the identity is nilpotent.
`HasSemisimplePart x s` asks for \(x=su\) with \(s\) semisimple, \(u\)
unipotent and \(su=us\). It is a relation, so this definition requires
no choice of a Jordan decomposition.

`StronglyRegular` requires the full centralizer of the semisimple
point to be a torus. `Elliptic` expresses \(A_{G_s}=A_G\) by a common
split torus embedded as a split component of the neutral centralizer
and, by composition, of the ambient group. `GeometricallyConjugate`
compares points of possibly different components over the algebraic
closure using every frame. On strongly regular points this is the
convention for stable conjugacy on p. 73.

## Orbits

Fix subgroups \(H_j\) in the components of \(G_V\). The intended
applications have \(Z_V\) in each \(H_j\), for instance the components
of \(G_V^Z\). `orbit` forms the set of points \(zhxh^{-1}\) for
\(z\in Z_V\) and \(h\in H_j\), retaining the component \(j\).
`Classes` collects these sets for \(x\in H_j\). Using sets distinguishes
the orbit from any particular lift and leaves its measure unspecified.

`semisimpleClasses` requires a semisimple representative \(s\) and
\(\zeta_V(z)=1\) whenever \(zs\) is conjugate to \(s\) in \(H_j\).
`HasSemisimpleClass` uses componentwise Jordan decomposition on lifts.
`IsIdentityClass` allows the identity orbit in each component, as
needed for unipotent support modulo \(Z_V\).

## Elliptic support

For an orbital class \(c\), `IsGlobalElliptic` asks for a rational
point of one global component whose semisimple part is elliptic over
\(F\), whose image under the diagonal localization belongs to \(c\),
and which is bounded at every place outside \(V\). `BoundedOutside`
allows any compact subgroup containing the point at each omitted place.
The definition makes no choice of a hyperspecial subgroup and imposes
no admissibility condition at \(V\).
