# The finite locally constant model of the reduction of a stable lattice

`Langlands.Henniart.Laumon.latticeReductionModelStatement` proves
`LatticeReductionModelStatement`. For a lisse `ℓ`-adic sheaf `F` on a nonempty open `U` of a
smooth integral curve over a finite field `k` with `ℓ ≠ char k`, suppose the generic Galois
action in a basis is given by matrices `A g` over the ring of integers `𝒪_E` of a finite
extension `E` of `ℚ_ℓ` in `ℚ̄_ℓ`. For any ring homomorphism `φ : 𝒪_E → Λ` to a finite field,
there is a finite locally constant étale sheaf `G` of `Λ`-modules on `U` whose generic Galois
action in a basis is given by `(A g).map φ` and whose compact-support Euler characteristic
satisfies `χ_c(U_k̄, G) = χ_c(U_k̄, F)`. The paired statement page explains the two cohomology
realizations used in this equality. [Statement](LatticeReductionEulerCharacteristicInputs.md)

The proof applies `latticeReductionModelReduction` to `monodromyLatticeEulerCharacteristic`, the
proof of `MonodromyLatticeEulerCharacteristicStatement`. The reduction constructs `G` from the action of
the étale fundamental group on the reduced matrices. It checks the generic Galois matrices of
`G` and computes the actions on the stalks of `F` and `G` at the geometric generic point of `U`.
Those stalk computations supply the hypotheses of the comparison, which gives the Euler
characteristic equality for the constructed `G`. [Reduction](LatticeReductionModelReduction.md)
[Comparison statement](LatticeReductionModelInputs.md)
[Comparison proof](MonodromyLatticeEulerCharacteristic.md)
