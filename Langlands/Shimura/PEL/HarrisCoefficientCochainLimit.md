# Finite Harris coefficient cochains and the limit of their reductions

`Langlands.Shimura.PEL.HarrisCoefficientCochainLimit` (namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`) applies the complete-cochain
comparison of `Langlands.Cohomology.InverseLimit.AdicCochains` to the Harris
coefficient ring. For a number field `K` and a finite place `p` of `ℚ`, the ring
`HarrisCoefficientIntegers K p` is the product of the completed integers of `K`
at the places above `p` (`Langlands.Shimura.Coefficients.HarrisLattice`), and
`harrisCoefficientPrime p` is the residue characteristic `ℓ` of `p`
(`Langlands.Shimura.PEL.HarrisTaylorCMEllAdicGaloisCohomology`).

## Main declarations

- `finite_harrisCoefficientReduction K p M r`: for a finitely generated module
  `M` over `HarrisCoefficientIntegers K p`, each reduction of `M` modulo `ℓ^r` is
  finite as a set.
- `harrisCoefficientCochainReductionLimitIso K p C hC q`: for a homological
  complex `C` of modules over `HarrisCoefficientIntegers K p` whose terms are
  finitely generated, the limit of the degree-`q` homologies of the reduction
  tower of `C` modulo powers of `ℓ` is isomorphic to the degree-`q` homology of
  `C`.

## Proof

The Library identifies the reduction of `M` modulo `ℓ^r` with the tensor
product of `M` with the quotient ring by `(ℓ)^r` (`reductionTensorIso`); this
quotient is the finite ring `HarrisEllCoefficientRing p K r`
(`harrisEllCoefficientRing_finite`), and a finitely generated module over a
finite ring is finite. The coefficient ring is `(ℓ)`-adically complete
(`isAdicComplete_harrisCoefficientIntegers`) and Noetherian, so finitely
generated modules over it are `(ℓ)`-adically complete
(`ValuationTheory.DiscreteValuationField.isAdicComplete_of_moduleFinite`).
`reductionCohomologyLimitIso` then gives the isomorphism.
