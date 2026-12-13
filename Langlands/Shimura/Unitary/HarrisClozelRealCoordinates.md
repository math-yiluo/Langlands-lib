# Real components under restriction to the rational places

For a CM section $\Phi$, `signaturePlaces` identifies the real embeddings $\tau$ of $E$ with the infinite places of $F$ by $\tau\mapsto[\Phi\tau]$. Its inverse restricts a representative of the complex place to the real subfield. Conjugation leaves this restriction unchanged, and the two extensions of the restriction define the same infinite place.

For Harris signature charts, `realFactorsEquiv_atPlace` compares two ways of evaluating an arbitrary division adele. Taking its rational infinite component under `divisionRationalAdelicEquiv` and applying the $\tau$-factor of `realFactorsEquiv` agrees with applying `signaturePlaceChart` to the component at $[\Phi\tau]$. The comparison itself only uses the charts. With the CM section hypothesis, `realDivisionProduct_atPlace` reindexes a product of local tests from an enumeration of real embeddings to all the infinite places of the CM field.

## Origin and proof

The compatibility follows from the construction of `signaturePlaceChart` via `FiniteUnitary.matrixChartOfCenterCompatible` and from `HarrisSignatureCharts.realMatrixEquiv_tmul`. The composite from the rational real completion through the two infinite completion maps into the chosen complex chart gives the ordinary real scalar, by `Complex.ringHom_eq_ofReal_of_continuous`. Tensor induction now reduces the comparison to a pure tensor. Pull the scalar out by linearity and use compatibility of the two matrix charts on $1\otimes a$. Apply the resulting identity to the rational adelic coordinates, using `divisionRationalAdelicUnits_rcoord`, naturality of the affine chart and `divisionAdelicTensorUnitsEquiv_atPlace_val`. Cancellation of the inverse charts and `Fintype.prod_equiv` give the product formula.
