# The full dual center in matrix coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.5, pp. 8–9, uses a class in $H^1(W_F,Z(\widehat G))$ and a representative
in the conjugation condition on an endoscopic datum. `MatrixCentreStatement`
compares this part of the pinned description with the matrix definitions
`Data.IsCocycle` and `Data.Cohomologous` for any `MatrixChart`.

For a chart with representation $R$, `MatrixChart.torusMatrix` is the
composition of the dual torus section with $R$ on complex points. It is
injective and takes the subgroup annihilating all coroots onto the full
matrix center. The induced equivalence gives `CentreCoordinates`. In
particular, a function on $W$ with values in this subgroup is continuous
in every lattice coordinate if and only if its matrix realization is
continuous. The pinned action of $w$ on the center becomes conjugation by
the matrix coordinate of any lift of $w$ to the L-group.

`MatrixChart.matrixCocycle` evaluates a continuous central cocycle in this
representation. Each matrix cocycle arises in this way from exactly one
pinned cocycle. Two pinned cocycles give the same central cohomology class
if and only if their matrix functions are cohomologous. This comparison
keeps every component of the center, including when the center is finite.
