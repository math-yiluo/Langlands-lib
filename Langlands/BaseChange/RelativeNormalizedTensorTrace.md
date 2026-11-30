# Normalized relative induction and tensor twisted traces

Let `B` be a block shape of `n`, `S` a refinement of `B` and `C = B.flatten S`.
For inner block representations `π i j` of `GL_{(S i).size j}(E)` the module
compares two models of the same representation of the Levi `M_B`:

- the external tensor over the blocks `i` of `B` of the normalized
  inductions `i_{P_{S i}}(⊗_j π i j)` of the inner block tensors, and
- the relative induction from `relParabolic E B C` of a representation `ρ` of
  `M_C`, twisted by a normalizing character `χ`, when `ρ` is isomorphic to the
  flattened tensor of the inner block tensors.

The comparison also matches the twisting operators: if the isomorphism
`e : ρ ≅ ⊗_i ⊗_j π i j` sends the coefficient operator `b` on `twist χ ρ` to
`a` times the tensor of the inner operators `A i j`, then the comparison sends
`relInducedSigmaIntertwiner` of `b` to `a` times the tensor of the induced
operators `inducedSigmaIntertwiner σ (S i) (A i)`.

## Declarations

- `relativeNormalizedInduction_tensor_twisted_of_prod` is the comparison for
  any character `χ` of `M_C` satisfying the product formula
  `χ m = ∏ i, δ_{S i}^{1/2}(m_i)`, where `m_i` are the nested Levi
  coordinates of `m` (`flattenedLeviProductEquiv`) and `δ_{S i}^{1/2}` is the
  half modulus `LocalFieldData.leviHalfModulus` of the general local-field data
  of the ambient instances.
- `relativeLeviHalfModulus_eq_prod` proves this product formula for
  `relativeLeviHalfModulus T B S` of a p-adic realization `T`, from
  `refinedLeviHalfModulus_eq_prod`. `relativeLeviHalfModulus_eq_prod_ofInstances`
  restates it with the half moduli of `LocalFieldData.ofInstances`.
- `relativeNormalizedInduction_tensor_twisted` is the comparison for
  `χ = relativeLeviHalfModulus T B S`.

## Proof

Normalized induction `i_{P_R}(τ)` is by definition smooth induction of
`τ ∘ proj` twisted by the parabolic half modulus. Its sections are literally
the sections of smooth induction of the half-twisted inflation
`(δ_R^{1/2} ⊗ τ) ∘ proj`, and the private identity-on-sections equivalence
`halfTwistInductionEquiv` carries the induced σ-operator of `A` to the induced
σ-operator of `A` regarded as an operator on the half twist
(`twistTwistedIntertwiner`). Tensoring these equivalences over the blocks of
`B` (`FiniteTensorFiltration.externalCongr`) commutes with the tensor
σ-operators, by the private `leviTensorIntertwiner_externalCongr`, which checks
the identity on pure tensors.

`relativeInduction_tensor_twisted` (module
`Langlands.BaseChange.TwistedLeviInductionTensor`) identifies the external tensor
of the smooth inductions of the half-twisted inner tensors with relative
induction of their flattened tensor, intertwining the tensor σ-operator with
`relInducedSigmaIntertwiner` of the flattened tensor operator. The product
formula shows that the flattened tensor of the half-twisted inner tensors is
`twist χ` of the flattened tensor of the inner tensors (checked on pure
tensors with `MultilinearMap.map_smul_univ`). Hence `e⁻¹` is an isomorphism
from the inflated flattened tensor to the inflation of `twist χ ρ`, and smooth
induction of it (`smoothInducedEquiv`) completes the comparison `J`.

For the operators, both sides are evaluated at `g ∈ M_B`
(`FiniteProductTensorBijective.smoothFunctions_ext`). After
`eval_relInducedSigmaIntertwiner` and `smoothInducedEquiv_eval` both are
values at the same vector `y` of the flattened tensor: `b (e⁻¹ y)` and
`a • e⁻¹ (A y)`, where `A` is the flattened tensor operator; the half twists do
not change its underlying linear map. Applying `e` and the hypothesis on `b`
proves equality.

The comparison is proved first for an abstract `χ` with the product formula and
then specialized.
