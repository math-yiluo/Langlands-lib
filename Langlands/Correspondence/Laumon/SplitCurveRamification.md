# Ramification index one for points of curve covers

The module `Langlands.Correspondence.Laumon.SplitCurveRamification` gives two criteria for a closed
point `y` of a finite generically separable cover `f : Y ⟶ X` of smooth curves over a field `κ` to
have ramification index `f.ramificationIndex y = 1`.

## From split embeddings

`ramificationIndex_eq_one_of_forall_algHom_mem_range` takes a discrete valuation ring `H` with
fraction field `F`, an embedding `ιF : F → Ω` into an algebraically closed field, the point
`x = f(y)` (with `hx : f y = x`), and a local homomorphism `φ : 𝒪_{X,x} → H` with
`¬ (maximalIdeal 𝒪_{X,x}).map φ ≤ (maximalIdeal H) ^ 2`. Its hypothesis `hsplit` asks that for
every `κ(X)`-algebra structure on `Ω` extending `𝒪_{X,x} → H → F → Ω`, every `κ(X)`-embedding
`κ(Y) → Ω` takes values in `ιF(F)`.

Proof. A local map from a discrete valuation ring that does not kill the maximal ideal is
injective (`injective_of_not_map_maximalIdeal_le`), so `𝒪_{X,x} → Ω` extends to the fraction field
`κ(X)` (`IsFractionRing.lift`); for this structure the values of every embedding on
`curveSemilocalRing f y` lie in `ιF(F)` and are integral over `H`, hence lie in `H`
(`exists_algebraMap_eq_of_eval₂_eq_zero`, `H` integrally closed). Then
`Langlands.CommutativeAlgebra.ramificationIdx_eq_one_of_forall_algHom_mem_range` gives
`(curvePrime f y).ramificationIdx = 1`, which is `f.ramificationIndex y` by
`ramificationIndex_eq_ramificationIdx`.

## Where the maximal ideal generates

`ramificationIndex_eq_one_of_map_maximalIdeal_eq`: if `𝔪_{f(y)} 𝒪_{Y,y} = 𝔪_y`, the image of the
chosen uniformizer of `𝒪_{X,f(y)}` generates `𝔪_y`, so it is a uniformizer of the discrete
valuation ring `𝒪_{Y,y}` and has order `1` (`Scheme.ord_algebraMap_stalk`, `Ring.ord_eq_addVal`,
`IsDiscreteValuationRing.addVal_uniformizer`).
