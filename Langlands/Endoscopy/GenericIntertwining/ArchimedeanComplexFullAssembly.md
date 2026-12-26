# The outer orbit of a complex full orthogonal Levi parameter

This module derives the compatibility between component descent and the
labelled parameter for the complex even orthogonal groups of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, §§1.7 and 2.5. The input flags are the widened cuts, so the
residual special orthogonal group always has dimension at least two.
The argument uses `ArchimedeanFullLevi` for the representations,
`ArchimedeanComplexEvenAssembly` for the product and
`ComplexClassicalParameterCompatibility` for the residual reflection.

## The same reflection on both sides

In `ComplexClassical`, `signedPerm_lastSign` computes the permutation
which inverts the last torus coordinate. On the first half of the
indices it sends the final index to its reversal and fixes the others.
Both this permutation and the middle swap commute with reversal, so
these formulas determine them. `outerReflection_eq_reflection` identifies
the matrices, and `evenReflect_eq_epsilonTwist` identifies the conjugation
homomorphisms on the special orthogonal group. Under
`EvenReflectionStatement`, `IsEvenParameter.epsilonTwist` now relates
the parameter of a residual representation to the parameter of its
pullback by this automorphism.

For a labelled homomorphism \(\varphi=(\varphi_k,\psi)\),
`reflectLeviParameter` keeps every \(\varphi_k\) and postcomposes
\(\psi\) with `evenReflect`. The projection formulas hold by definition.
`reflectLeviParameter_ambient` follows by applying
`reflection_conj_leviHom` to the block matrix, so the two images in the
ambient dual group are conjugate by an element of the full orthogonal
group (`conjugateIn_reflectLeviParameter`).

## Component descent

`IsEvenLeviParameter.reflect_of_model` transports the parameter to an
irreducible unitary tempered representation whose block models are
obtained by reflecting the residual factor. It uses
`specialComplex_blocks_of_isTempered` for temperedness of the reflected
factor and the residual reflection comparison above for its parameter.

`fullComplex_parameter_cases` starts from an irreducible representation
of the full Levi satisfying component temperedness. It uses
`levi_tempered_cases` and `exists_isEvenLeviParameter` to obtain a
labelled parameter on a special orthogonal restriction or constituent.

* If the restriction is irreducible, `onSubgroup_outer` supplies the
  reflected model on that same restriction. Both parameters represent it.
* Otherwise the reflection exchanges two orthogonal complementary
  constituents. `part_outer` transports the model of the first to the
  second. Their parameters can be chosen to be reflections of one another.

The theorem assumes `TemperedGLParameterStatement` and, on the residual
group, `EvenTemperedPresentationStatement` and `EvenReflectionStatement`.
The resulting parameters are continuous and bounded by the properties
of `IsEvenLeviParameter`. The result gives compatible representatives
on the restriction. It does not classify extensions to the full group
or distinguish those extensions by a parameter.
