# Splitting the coefficient space of a positive scalar character

Let \(D\) be a central simple unitary datum with Harris charts \(C\). Let \(\rho\)
be a finite-dimensional algebraic representation of the similitude group over a
field \(K\) embedded in \(\mathbf C\). Write \(V = \mathbf C \otimes_K W\) for the
complex coefficient module and \(V_\chi \subset V\) for the vectors on which the
positive real scalar subgroup acts through \(\chi\).

`CoefficientPositiveScalarCharacterSplittingStatement` says that absolute
irreducibility of \(\rho\) gives a retraction of \(V_\chi \hookrightarrow V\)
intertwining both actions of the Harris archimedean pair.
`coefficientPositiveScalarCharacterInclusion_split` proves it, and
`unitaryCoefficientPositiveScalarCharacterInclusion_split` restricts the
inclusion and retraction along `actualUnitaryPairInclusion`.

The proof uses `isIrreducible_pointRepresentation_of_absolute` to pass to the
representation of the complex points. The change of coefficients from
\(\mathbf R\) to \(\mathbf C\) and the tower map from \(K\) to \(\mathbf C\) both
preserve scalar similitudes. Those similitudes commute with every complex point,
so `mapsTo_characterVectors` makes \(V_\chi\) stable under the full complex point
group. Irreducibility then gives \(V_\chi = 0\) or \(V_\chi = V\).
In the first case the retraction is zero. In the second it is the identity with
codomain restricted to \(V_\chi\). In both cases the retraction commutes with the
group and Lie algebra actions because the character space carries their
restrictions.
