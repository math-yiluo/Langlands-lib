# Twisted traces of associated relative inductions of irreducible coefficients

The module proves the irreducible case of the associated-Levi induction
identity on a Levi product `M_B` of `GL_n` over a cyclic extension `E/F` of a
p-adic field. Let `Q` and `S` be refinements of the block shape `B`, and let
`w ∈ blockWeyl B` conjugate the flattened Levi `M = B.flatten Q` to
`N = B.flatten S`. Then normalized relative induction from `M` of an
irreducible admissible σ-pair `(ρ, a)` and normalized relative induction from
`N` of its transport `ρ ∘ e⁻¹` (with `e = leviConjugation M N w hw`) have equal
twisted distributions on `M_B`. The induced twisting operators are
`relInducedSigmaIntertwiner` of coefficient operators acting by the same linear
map as `a`. The result takes local integrability of twisted characters,
`TwistedCharacterLocalIntegrabilityStatement` in the induced carrier universe,
as a premise.

## Declarations

- `twistedDistribution_external_congr`: if two families of admissible
  representations of the factors `H i` of a finite product have equal twisted
  distributions for every Haar measure on each factor, then their external
  tensor products, with the tensor product operators, have equal twisted
  distributions for every Haar measure on `∏ H i`. The proof writes both sides
  with the product formula `productMeasureTwistedTrace` on pure tensor tests
  and concludes by `distribution_ext_piTensor`.
- `piTensor_congr_comm`: factorwise commuting squares of linear equivalences
  give a commuting square of their `PiTensorProduct.congr` maps, checked on
  pure tensors.
- `conjugatesLevi_block_of_blockPermOf`: if the block-diagonal permutation
  `blockPermOf B τ` conjugates `B.flatten Q` to `B.flatten S`, then each `τ i`
  conjugates `Q i` to `S i`. This uses the criterion
  `TotalConjugatingCount.conjugatesLevi_iff`, `blockPermOf_index` and
  `ProductLeviMinimalIndex.blockIndex_flatten_index_eq_iff`.
- `relInduced_twistedDistribution_congr`: relative inductions of isomorphic
  coefficients have equal twisted distributions when the isomorphism matches
  the coefficient operators. The induced isomorphism `smoothInducedEquiv`
  matches the induced operators by evaluation at points of `M_B`.
- `relInduced_twistedDistribution_eq_of_tensorFactors`: the identity for a
  coefficient `ρ` of `B.flatten Q` with an isomorphism `eρ` onto the flattened
  tensor of block tensors of irreducible admissible representations
  `π i j` of `GL_{(Q i).size j}(E)`, when `eρ` sends `a` to a scalar `s` times
  the tensor of block σ-intertwiners `A i j`. The two normalizing characters
  are only required to satisfy the inner half-modulus product formula.
- `twistedDistribution_associatedInduction_of_irreducible`: the irreducible
  case of `TwistedLeviAssociatedInductionStatement`, for the relative half
  moduli `relativeLeviHalfModulus T B Q` and `relativeLeviHalfModulus T B S` of
  a p-adic realization `T`.

## Proof

**Tensor coefficients.** For `relInduced_twistedDistribution_eq_of_tensorFactors`,
the transported coefficient is identified with the flattened tensor of the
block-associated representations `associatedBlockRepresentation (hτ i) (π i)`.
This is the composite of the inverse of the block transport
`CuspidalInductionJacquetConstituent.blockTransportEquiv` with the external
tensor of the block equivalences `associatedLeviTensorEquiv`. The inverse of
the block transport has, pointwise, the same underlying linear map as `eρ`
(the identity `hBT` for `BT.symm` in the proof), so the transported
operator `c`, which acts by the same linear map as `a`, again goes to `s` times
a tensor operator. The block identities `associatedLeviTensorEquiv_sigma` and
`piTensor_congr_comm` identify that tensor operator with the tensor of the
associated block σ-intertwiners `associatedBlockSigmaIntertwiner`.

`relativeNormalizedInduction_tensor_twisted_of_prod` then identifies each
induced representation with the external tensor over the blocks of `B` of the
normalized inductions `i_{P_{Q i}}(⊗_j π i j)`, respectively
`i_{P_{S i}}(⊗_j π' i j)`. It sends `relInducedSigmaIntertwiner` to `s` times
the tensor of the operators `inducedSigmaIntertwiner`. By
`twistedDistribution_eq_of_equivariant` and `twistedDistribution_smul`, both
twisted distributions are `s` times the twisted distributions of these external
tensors. On each block, `associatedInducedTwistedDistribution_eq` (one `GL`,
under the local-integrability premise) gives equality for every Haar measure,
and `twistedDistribution_external_congr` combines the blocks.

**Irreducible coefficients.** `ProductLeviMinimalIndex.exists_blockPermOf`
writes `w = blockPermOf B τ`, and `conjugatesLevi_block_of_blockPermOf` gives
the blockwise conjugations. In rank `0` the refinements agree, the Levi is a
point, and the transported coefficient equals `ρ`, so
`relInduced_twistedDistribution_congr` applies. In positive rank,
`CuspidalSupport.padicLeviAdmissibleFactorization` writes `ρ` as a block tensor
of irreducible admissible representations of the factors of `B.flatten Q`.
Each factor is σ-stable. Since `ρ` is σ-stable, the external tensor of the
σ-twisted factors is isomorphic to the external tensor of the source factors.
Regarded as a subquotient of the source tensor, it gives that each σ-twisted
factor is a subquotient of the corresponding source factor
(`FiniteTensor.isSubquotient_factor_of_external`, which uses irreducibility of
the source factors). Both are irreducible representations of the factor group,
so they are isomorphic
(`CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient`). This
is the private `exists_sigmaStable_blockFactors`.
`FiniteTensor.flattenedTensorRegroupEquiv` regroups the flat block tensor as
the flattened tensor of nested block tensors, with the rank casts transported
by the private `smoothRep_cast_prop`. Choose σ-intertwiners on the factors.
The composite of `a` with the inverse of the transported tensor operator is a
self-intertwiner of the irreducible admissible `ρ`, hence a scalar `s` by
`admissibleSchur_scalarEndomorphism`. This is the hypothesis of
`relInduced_twistedDistribution_eq_of_tensorFactors`, with the product formula
for the relative half moduli supplied by
`relativeLeviHalfModulus_eq_prod_ofInstances`.

## Sources

- J. D. Rogawski, *Trace Paley-Wiener theorem in the twisted case*,
  Transactions of the American Mathematical Society 309 (1988), 215–229,
  proof of Lemma 8.2, printed pp. 222–223. There the associated-induction
  identity `i_{G N(w)} ∘ w (σ) = i_{G M(w)} (σ)` is stated for all
  `σ ∈ R(M(w)*)` as an identity in `R(G*)`. Here `R(G*)` is the quotient of
  `R₀(G*) ⊗_ℤ ℂ` by the root-of-unity scaling relations `[π^c] − c[π]` (§2,
  printed pp. 216–217). The formulas (a) and (b) of Lemma 8.2 are congruences
  modulo `R(G*)°`. Here the identity is proved for irreducible coefficients as
  an equality of twisted distributions, through the twisted induced character
  formula on one `GL` and the tensor decomposition over the blocks of `B`.
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley-Wiener theorem for
  reductive p-adic groups*, Journal d’Analyse Mathématique 47 (1986), 180–192,
  Lemma 5.4(iii), for the untwisted identity of normalized inductions from
  conjugate Levis.
