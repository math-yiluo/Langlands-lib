# The toric part of the fixed Tate module lies in the augmentation submodule

`strictHenselianToricKernelAugmentation` proves
`StrictHenselianToricKernelAugmentationStatement` at every universe. Let `W` be a strictly
Henselian discrete valuation ring with fraction field `L`, `A` an abelian variety over `L`
with Néron model `N`, `ℓ` a prime invertible in `W`, and `t` a monomorphism from a split
torus to the geometric special fibre of `N`. Then for every vector `w` of the rational
`ℓ`-adic Tate module of the torus, the preimage `sp⁻¹ (V_ℓ(t) w)` under the specialization
isomorphism `sp` from the fixed part `V` lies in the augmentation submodule
`⨆ g, range (ρ g - 1)` of the monodromy representation. This is the inclusion (2.4.6) of
SGA 7 I, Exposé IX, Théorème 2.4 a), in a form that uses no dual abelian variety.

The proof applies `strictHenselianToricKernelAugmentationReduction` (module
`Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationReduction`), which proves
`StrictHenselianToricWeilOrthogonalityStatement → StrictHenselianToricKernelAugmentationStatement`,
to `strictHenselianToricWeilOrthogonality` (module
`Langlands.AbelianScheme.StrictHenselianToricWeilOrthogonalityProof`), which proves the
premise.

- The premise says that the rational `ℓ`-adic Weil pairing along the Mumford homomorphism
  of an ample line bundle vanishes between the vectors `sp⁻¹ (V_ℓ(t) w)` and the fixed part
  (the polarized form 2.5 of (2.4.6)).
- The reduction makes this pairing a nondegenerate `ℚ_ℓ`-valued form on the rational Tate
  module, invariant under monodromy because `W` contains the `ℓ`-power roots of unity. For
  such a form, the vectors orthogonal to every fixed vector are exactly the augmentation
  submodule (`Langlands.LinearAlgebra.mem_augmentation_of_forall_fixed_eq_zero`).
