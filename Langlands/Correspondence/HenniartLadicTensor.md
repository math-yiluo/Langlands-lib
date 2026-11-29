# Continuity of tensor products of ℓ-adic representations

Module `Langlands.Correspondence.HenniartLadicTensor`, namespace
`Langlands.Henniart.LocalNumerical`.

- `continuous_tprod_moduleTopology`: let `ρV`, `ρW` be representations of a topological group on
  finite-dimensional `ℚ̄_ℓ`-spaces (`ℚ̄_ℓ = PadicAlgCl ℓ`). If both are continuous for the module
  topologies on the endomorphism algebras, so is `ρV.tprod ρW`. The map
  `(A, B) ↦ A ⊗ B = TensorProduct.mapBilinear _ V W V W A B` is bilinear on finite-dimensional
  spaces, hence continuous (Mathlib's `IsModuleTopology.continuous_bilinear_of_finite_left`), and
  `g ↦ ρV g ⊗ ρW g` is its composite with the continuous map `g ↦ (ρV g, ρW g)`.
- `isLadicContinuous_tprod`: for `IsLadicContinuous` finite-dimensional representations `V` and
  `W`, the tensor product `FiniteRepresentation.of (V.representation.tprod W.representation)` is
  `IsLadicContinuous`.

Both declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
