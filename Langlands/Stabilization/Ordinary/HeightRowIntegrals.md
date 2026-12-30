# Integration by blocks of places

`Langlands.Stabilization.Ordinary.HeightRows.integral_blocks` gives the
product formula needed to evaluate orbital integrals of test tensors
in the block convention of `Langlands.Endoscopy.Global.PlaceTests`.
For σ-finite measures `μ v` on the factors indexed by `V`, take one integrable
function `g` on the product at all infinite places and an integrable function
`f p` at each finite place in `V`. Their product on the full tuple is
integrable and its integral is the integral of `g` times the product of
the integrals of the `f p`. No factorization of `g` is required.

The hypothesis `harch` identifies `V` with the disjoint sum of all infinite
places and `V.toRight`. The proof reindexes the product measure along this
bijection with `measurePreserving_piCongrLeft` and splits it using
`measurePreserving_sumPiEquivProdPi`. On the finite-place factor it applies
`Integrable.fintype_prod_dep` and `integral_fintype_prod_eq_prod`.
`Integrable.mul_prod` and `integral_prod_mul` combine this factor with `g`.
Transport along the measure-preserving equivalence gives the result on `V`.
