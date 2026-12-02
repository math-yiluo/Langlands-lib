# Arithmetic subgroups of the complex Harris CM level

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.1, printed p. 92, describes the complex level by double cosets. Fix an
archimedean representative \(t\) and a finite-adelic representative \(g\). The
stabilizer of \(gU\) in the rational group consists of the \(\gamma\) with
\(g^{-1}\gamma_f g\in U\). The Lean definition uses the ordinary level
`CompactOpenLevel.inverseOpposite U.obj` in this condition.

The multiplier of a rational stabilizer element has absolute value one by the
compact-multiplier theorem. Its conjugate at the finite adeles lies in the level
and has the same multiplier. A positive multiplier is therefore one.
`cmHarrisRationalComponentGroup` is the intersection of this stabilizer with the
rational multiplier kernel. The map `cmHarrisRealComponentMap` sends \(\gamma\)
to \(t^{-1}\gamma_\infty t\) through the identification of the real multiplier
kernel with the norm-one group. It is injective by the real chart comparison
and injectivity of the diagonal map. `cmHarrisComponentLattice` is its image.

The sufficient-smallness condition in Harris–Taylor, §III.1, printed p. 91,
gives a finite place where the projection of the level has no nonidentity
element of finite order. A finite-order rational element in the stabilizer
conjugates into the level and projects to the identity there. Diagonal
injectivity at that completion forces the rational element to be the identity.
The image in the norm-one group inherits torsion-freeness.
