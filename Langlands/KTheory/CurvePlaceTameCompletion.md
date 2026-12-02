# Compatibility of the tame symbol with completion at a curve place

Let `F` be a function field over a finite field `k`, with its given compatible
structures over `k` and `RatFunc k`, and let `v : AlgebraicCurve.Place k F` be a
place with completion `E = curvePlaceCompletion v`. The module
`Langlands.KTheory.CurvePlaceTameCompletion` proves that the tame symbol at `v`
commutes with completion.

`curvePlaceTameSymbol_completion v a b` states, for units `a, b` of `F`, that the
image of `curvePlaceTameSymbol v a b` under `curvePlaceValuativeResidueEquiv v`
(the residue field of `v` identified with the residue field of `E`) equals the
image under `discreteResidueEquiv E` of the tame symbol
`tameSymbol (discreteLocalValuation E) (f a) (f b)`, where `f : Fˣ →* Eˣ` is the
map of units induced by `F → E`, taken for the intrinsic discrete valuation of the
local field `E`.

## Proof

Both tame symbols are residues of Milnor's signed quotient
`(-1)^(ij) a^j b^(-i)`, where `i` and `j` are the orders of `a` and `b`.

1. The private lemma `curvePlaceCompletion_discreteValuation` proves that the
   intrinsic discrete valuation `discreteLocalValuation E` of the completion is its
   completed adic valuation `Valued.v`. Both valuations induce the valuative
   relation of `E`, so they are equivalent; both are onto `ℤᵐ⁰`
   (`discreteLocalValuation_surjective` and
   `HeightOneSpectrum.valuedAdicCompletion_surjective`), and
   `valuation_eq_of_isEquiv_of_surjective` turns the equivalence into equality.
2. Hence the order of the image of `x ∈ Fˣ` for the intrinsic valuation of `E` is
   the order `v.ord x`: the completed adic valuation restricts to the adic valuation
   of `v` on `F` (`HeightOneSpectrum.valuedAdicCompletion_eq_valuation'`), and
   `valuationOrder_adicValuation` identifies its order with `v.ord`.
3. With equal orders, the signed quotient of the images in `E` is the image of the
   signed quotient in `F` (`val_tameSymbolUnit`, `coe_curvePlaceTameSymbol`), and
   `curvePlaceValuativeResidueEquiv_residue` says that reducing an integral element
   of `F` at `v` and transporting it agrees with reducing its image in the valuation
   ring of `E`.

## Source

The tame symbol is the homomorphism of Milnor, *Introduction to Algebraic
K-Theory* (1971), Lemma 11.5, printed p. 98
(`milnor-1971-introduction-algebraic-k-theory`), given by the residue of the signed
quotient above. The comparison with the completion is the observation that this
formula depends only on the orders and on the residue map, both of which are
preserved by completion.
