# Proof of the character laws for twisted transfer on a finite product

The theorem `Langlands.Endoscopy.Tempered.DirectProduct.characterProduct` proves
`Langlands.Endoscopy.Tempered.DirectProduct.CharacterProductStatement` (module
`Langlands.Endoscopy.Tempered.CharacterProductStatement`) for all universe levels
`b, j, h, g, u` and every finite index type `ι` with decidable equality. The proof is
group theory and point-set topology; it uses no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. All lemmas below are in the namespace
`Langlands.Endoscopy.Tempered.DirectProduct`.

The conventions are those of the statement page: kernel characters enter inversely,
$\Delta(zy,x^{-1}\delta\theta(x))=\kappa(z)^{-1}\omega(x)\Delta(y,\delta)$, following
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, Lemma 5.1.C, and the test
functions satisfy $f(zy)=\kappa(z)^{-1}f(y)$ as in Mœglin–Waldspurger I.2.4. The proof
only combines the individual laws; it takes no further input from these sources.

## Coordinate formulas

- `kernelCoordinates_apply_coe` and `kernelCoordinates_symm_apply_coe`: the coordinates
  of `kernelCoordinates π` and of its inverse are the components of the underlying
  tuple (both hold by definition).
- `externalCharacter_apply`: `externalCharacter ω x = ∏ i, ω i (x i)`, from
  `MonoidHom.finsetProd_apply`.
- `externalCharacter_mulSingle`: on the element `Pi.mulSingle i x`, equal to `x` at `i`
  and to `1` elsewhere, the external product takes the value `ω i x`
  (`Fintype.prod_eq_single`).
- `auxiliaryProduct_apply`: `auxiliaryProduct π κ z = ∏ i, κ i zᵢ`, where `zᵢ` is the
  `i`-th coordinate `kernelCoordinates π z i`.
- `whittakerCharacter_apply`: `whittakerCharacter U χ v = ∏ i, χ i vᵢ`, where `vᵢ` is
  `subgroupCoordinate U i v`.

## The auxiliary character

- `auxiliaryProduct_mulSingle`: `auxiliaryProduct π κ` takes the value `κ i z` on
  `(kernelCoordinates π).symm (Pi.mulSingle i z)`, since `kernelCoordinates π` undoes
  its inverse and `externalCharacter_mulSingle` applies.
- `eq_auxiliaryProduct_iff`: a character `ρ` of the kernel of `MonoidHom.piMap π` equals
  `auxiliaryProduct π κ` if and only if
  `ρ ((kernelCoordinates π).symm (Pi.mulSingle i z)) = κ i z` for all `i` and `z`. The
  forward direction is the previous lemma. For the converse, the characters
  `ρ ∘ (kernelCoordinates π).symm` and `externalCharacter κ` of the product
  `∀ i, (π i).ker` agree on every element `Pi.mulSingle i z`, so they are equal by
  Mathlib's `MonoidHom.pi_ext`, which requires no commutativity of the factors (it writes
  a tuple as the commuting product of its single-coordinate elements). Composing with
  `kernelCoordinates π` gives `ρ = auxiliaryProduct π κ`.
- `continuous_kernelCoordinates`: each coordinate of `kernelCoordinates π` is the
  restriction of a projection of the product topology to the subtype, hence continuous
  (`continuous_pi`, `Continuous.subtype_mk`).
- `continuous_externalCharacter`: if every `ω i` is continuous, so is
  `x ↦ ∏ i, ω i (x i)`, since multiplication on `ℂˣ` is continuous
  (`continuous_finsetProd`).
- `continuous_auxiliaryProduct`: the composite of the two previous maps.

## Auxiliary test functions

`auxiliaryTest_tensor`: if every `f i` satisfies `AuxiliaryTest (π i) (κ i)`, the tensor
`y ↦ ∏ i, f i (y i)` satisfies `AuxiliaryTest (MonoidHom.piMap π) (auxiliaryProduct π κ)`.
After choosing the data of the hypotheses coordinatewise:

- Transformation law: the `i`-th component of `z * y` is `zᵢ * y i`, so the tensor at
  `z * y` is `∏ i, κ i (zᵢ)⁻¹ * f i (y i)`. Splitting the product
  (`Finset.prod_mul_distrib`, `Finset.prod_inv_distrib`) and `Units.coe_prod` give
  `(auxiliaryProduct π κ z)⁻¹ * ∏ i, f i (y i)`.
- Local constancy: by `IsLocallyConstant.iff_eventually_eq` it suffices that near each
  point `x` every factor `y ↦ f i (y i)` is eventually constant, which holds since `f i`
  is locally constant and the projection is continuous; finitely many such
  neighbourhood conditions hold together (`Filter.eventually_all`). This is the argument
  of `Langlands.HarmonicAnalysis.SchwartzBruhat.piTensor`.
- Support: with compact sets `K i` for the factors, the product `Set.univ.pi K` is
  compact (`isCompact_univ_pi`). If the tensor at `y` is nonzero then every factor
  `f i (y i)` is nonzero (`Finset.prod_eq_zero`), so `π i (y i) ∈ K i` for every `i`.

## Transfer laws

- `transferLaw_factorProduct`: if every `Δ i` satisfies
  `TransferLaw (π i) (κ i) (θ i) (ω i)`, then `factorProduct Δ` satisfies `TransferLaw`
  for `MonoidHom.piMap π`, `auxiliaryProduct π κ`, `piTwist θ` and
  `externalCharacter ω`. The `i`-th component of `twistedConj (piTwist θ) x δ` is
  `twistedConj (θ i) (x i) (δ i)` by definition, so the left side is the product of the
  left sides of the individual laws. The right sides multiply to
  `(∏ i, κ i zᵢ)⁻¹ * (∏ i, ω i (x i)) * ∏ i, Δ i (y i) (δ i)`, which is the asserted
  value by `auxiliaryProduct_apply`, `externalCharacter_apply` and `Units.coe_prod`.
  No factor needs to be nonzero.
- `factorProduct_changeLift`: assume the individual laws with trivial source characters.
  For lifts `y, y'` with `MonoidHom.piMap π y' = MonoidHom.piMap π y`, the displacement
  `liftDifference (MonoidHom.piMap π) e` has underlying element `y' * y⁻¹`, and
  `(y' * y⁻¹) * y = y'` (`inv_mul_cancel_right`). The previous lemma with
  `ω = fun _ => 1`, applied at this displacement, gives the value at `y'`; the external
  product of the trivial characters is `1`.

## Whittaker data

- `preservesCharacter_piTwist`: if every `θ i` preserves `(U i, χ i)`, then `piTwist θ`
  preserves `(Subgroup.pi Set.univ U, whittakerCharacter U χ)`. Membership of
  `piTwist θ x` in the product subgroup means `θ i (x i) ∈ U i` for all `i`, that is
  `x i ∈ (U i).comap (θ i) = U i` (`Subgroup.mem_pi`, `Subgroup.mem_comap`). For `v` in
  the product subgroup with `piTwist θ v` in it, the `i`-th coordinate of
  `piTwist θ v` is `θ i vᵢ`, so the two products of `whittakerCharacter_apply` agree
  factor by factor by the individual character identities.
- `whittakerCharacter_eq_sum`: if `χ i v = ψ ((s i v).toAdd)` for a unitary additive
  character `ψ` of `F` and homomorphisms `s i : U i →* Multiplicative F`, then
  `whittakerCharacter U χ v = ψ (∑ i, (s i vᵢ).toAdd)`. The proof shows
  `ψ (∑ i ∈ t, a i) = ∏ i ∈ t, ψ (a i)` for every finite set `t` by induction on `t`
  (`AddChar.map_add_eq_mul`), and then compares factors through
  `whittakerCharacter_apply` and `Units.coe_prod`.

## The theorem

`characterProduct` introduces the index type and assembles the parts: the restriction
criterion `eq_auxiliaryProduct_iff`; for every choice of topologies
`continuous_auxiliaryProduct` and `auxiliaryTest_tensor`; for every family of source
groups `transferLaw_factorProduct` and `factorProduct_changeLift`; and for every family
of subgroups with characters `preservesCharacter_piTwist` and
`whittakerCharacter_eq_sum`.
