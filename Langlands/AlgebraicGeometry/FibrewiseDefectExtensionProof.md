# Field extension invariance of the fibrewise normalization defect

`Langlands.AlgebraicGeometry.fibrewiseDefectExtensionInvariant` proves
`FibrewiseDefectExtensionInvariantStatement` for the invariant defined in
`Langlands.AlgebraicGeometry.FibrewiseNormalizationDefect`. For the
geometric point \(a:\operatorname{Spec}K\to U\) and its extension along
\(e:\operatorname{Spec}K'\to\operatorname{Spec}K\), the result is
\[
  \delta_{K'}(a\circ e)=\delta_K(a).
\]
Here \(f:Y\to U\) is quasi-compact and locally of finite type, the finite
group acts on \(Y\) over \(U\) and on a finite free integral lattice, and
both fields are algebraically closed.

## Comparing fibres and their normalizations

Express \(e\) as the spectrum of a ring homomorphism and use it to make
\(K'\) a \(K\)-algebra. Put \(X=Y_a\) and \(X'=Y_{a\circ e}\).
`DefectExtension.projection` constructs \(p:X'\to X\) by the pullback
property. Cancelling the square defining \(X\) proves that \(p\) is base
change along \(e\). Checking the projections to \(Y\) and
\(\operatorname{Spec}K\) proves equivariance. Both fibres are Noetherian,
and \(p\) is flat, surjective and universally open.

`DefectExtension.defects_eq` compares the **sets** of defect values.
The geometric arguments are in [Geometry](FibrewiseDefectExtension/Geometry.md).

* From a normalization of \(X\) with a lifted action, take the pullback
  to \(X'\). Normality persists over an extension of the algebraically
  closed field, and the resulting normalization admits a lifted action.
* From a normalization of \(X'\) with a lifted action, take the image of
  its dense normal open in \(X\). Descent of normality for flat local maps
  makes this a dense normal open. The finite normalization of \(X\) then
  satisfies `IsCurveNormalization` and admits a lift of the group action.
  Uniqueness identifies its base change with the given normalization of
  \(X'\).

## Comparing the values

In either direction the two normalizations form a cartesian square over
\(p\). Uniqueness of lifts makes the square equivariant, including for the
original choice of lifted action. In `DefectExtension.value_eq`,
[Sections](FibrewiseDefectExtension/Sections.md) identifies scalar extension
of the global sections of the normalization quotient with the corresponding
sections upstairs, compatibly with the action. [Linear](FibrewiseDefectExtension/Linear.md)
then compares the fixed spaces after tensoring with the dual of the
extended lattice. Expanding coefficients in a basis of \(K'\) over \(K\)
works in every characteristic and requires no finite-dimensionality
assumption on the sections.

Thus each value in either set occurs in the other. Applying `sInf` to the
set equality proves the theorem, including the empty case. The argument
does not assume that the entire fibre is reduced.
