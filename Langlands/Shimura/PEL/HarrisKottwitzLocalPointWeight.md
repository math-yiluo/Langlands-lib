# Harris stalk weights from finite local good reduction

`HasFiniteLocalGoodReduction` records a finite descent of the geometric point, a local ring mapping into the valuation ring in the algebraic closure, and an abelian scheme over the local ring with the specified generic fibre. The maps agree over the place localization and at the generic point.

`cmHarrisCoefficientPoint_hasWeilEigenvalues_of_localGoodReduction` applies the finite-field comparison to the abelian scheme in the framed representative at the factored component point. A coefficient prime nonzero in the place residue field is also nonzero in the residue field of the good model. The resulting comparison for inverse prime Tate monodromy is the input to the Harris coefficient weight calculation. This implements the specialization step in Kottwitz, *Points on some Shimura varieties over finite fields*, §16.
