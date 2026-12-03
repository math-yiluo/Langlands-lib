# Compact connected components of the Harris CM level

`harrisUnitaryDomainInclusion` is the map from the norm-one symmetric space
\(G^1/K_c\) to \(G(\mathbb R)/K_\infty\) induced by the inclusion of the real
groups. It is equivariant and continuous. At a fixed sufficiently small level
\(U\), an archimedean representative \(t\) and a finite-adelic representative
\(g\) give the map \(y\mapsto[t y,g]\). The definition
`cmHarrisComponentProjection` descends it to the orbit quotient by
`cmHarrisComponentLattice`. Indeed, acting on \(y\) by \(t^{-1}\gamma_\infty t\)
inserts \(\gamma_\infty\) in the first slot and replaces \(g\) by
\(\gamma_f g k\) in the second, where \(k=(g^{-1}\gamma_f g)^{-1}\) lies in the
ordinary level.

`CMHarrisCompactComponentsStatement` states that for a division algebra the
complex level is homeomorphic to the disjoint union of these quotients for
finitely many pairs \((t,g)\). The forward homeomorphism is fixed to be the
component projection on each summand. The norm-one domain is contractible.
Each arithmetic subgroup is discrete, its left quotient of \(G^1\) is
compact, and its orbit projection on \(G^1/K_c\) is a covering map.
Torsion-freeness of the arithmetic subgroups follows from
`cmHarrisComponentLattice_torsionFree`. The summands are connected because
they are continuous images of the contractible domain, and the sum topology
makes them open and closed.

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.1, defines sufficient smallness on printed p. 90 and gives projectivity
on p. 91 in the division-algebra setting. Page 92 decomposes the complex
moduli space into copies of the double quotient. `cmHarrisComplexPoints D C U`
is the single double quotient studied here, whose compactness follows from
projectivity and this decomposition. A compact open level makes the
finite-adelic quotient discrete. Within each connected
orbit of the positive-multiplier real group the stabilizing rational
multipliers are positive and therefore one. This gives the subgroup
\(\Delta(t,g)\) after conjugation by \(t^{-1}\). The symmetric space geometry
is the Cartan decomposition used in Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, 2nd ed.,
Chapter VII, §2, printed pp. 139–140. It supplies a contractible domain and the
compact subgroup \(K_c\). Discreteness of the arithmetic stabilizer makes its
action proper on this domain, and torsion-freeness makes the action free.
Compactness of the component and the compact fibers \(K_c\) give the compact
left quotient by \(\Delta(t,g)\).
