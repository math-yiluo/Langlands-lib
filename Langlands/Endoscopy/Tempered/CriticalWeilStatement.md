# Standard charts for the linear Weil restriction

Fix a Hecke stage over $F$ with group identified with
$\operatorname{Res}_{K/F}\mathrm{GL}_{r+1}$, a normalized discrete induction
datum and standard coordinates. Assume the local groups used for the Hecke
stage come from adelic levels and its main action has twisting character
$\chi\circ\det$ in the transported matrix coordinates. The upper adelic
quotient is assumed compact in the additive sense of `AdeleQuotient`.

`weilMatrixInclusion` inserts a local matrix at $w\mid p$ via the inverse
adelic comparison followed by projection at $p$. `WeilSatake` requires that
outside a finite set of base places, at each good $p$ and for every Frobenius
lift, the Hecke evaluations on these inserted standard diagonals are the
standard spherical scalars for the eigenvalues of the indicated block of
Frobenius raised to the residue degree. The characteristic polynomial specifies
the eigenvalues with multiplicity.

`CriticalWeilStatement` obtains `StandardFactors` with twist given by the
finite uniformizer values of $\chi$. Assuming also surjectivity of the stage's
Satake parametrization, it obtains `StandardCharts` for each irreducible
subrepresentation. The local Satake formula and surjectivity are hypotheses.

This specializes `CriticalCoordinatesStatement` using the local maps in
`Langlands.Global.WeilLocalFactorsStatement`, the isometry in
`Langlands.Global.CanonicalWeilIsometryStatement`, and the determinant
normalization of `Langlands.Automorphic.LocalDeterminantCharacter`.
