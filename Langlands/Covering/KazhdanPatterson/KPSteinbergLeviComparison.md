# Levi comparison for the parameter-twisted Steinberg cocycle family

The parameter-\(c\) cocycle of the family is the pointwise product of the
parameter-zero Steinberg cocycle and the \(c\)th power of the pairing on
the two determinants. The defining formula for `powerBruhatKPCocycle`
identifies that product with `steinbergKPCocycle` at parameter \(c\).
`kpSteinbergFamily_diagonal` applies the diagonal formula to this family.

`kpSteinbergLeviMapData` lifts the ordered block-diagonal embedding to
the covered groups, preserving the coefficient and using the constant-one
cochain. Its compatibility equation is `blsBlockFormula`. It has the same
injectivity hypothesis for the torus-defect quotient projection of each
block, along with skew symmetry of the pairing and the defect formulas
for the coefficient homomorphisms.

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. Reine Angew. Math. 507 (1999), Theorem 11, pp. 156–157,
doi:10.1515/crll.1999.507.131. Kaplan, Lapid and Zou, *Classification of
irreducible representations of metaplectic covers of the general linear group
over a non-archimedean local field*, Represent. Theory 27 (2023), §4.1,
doi:10.1090/ert/659.
