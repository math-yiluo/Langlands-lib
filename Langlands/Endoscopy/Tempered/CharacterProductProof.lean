import Langlands.Endoscopy.Tempered.CharacterProductStatement

/-!
# Proof of the character laws for twisted transfer on a finite product

This file proves `Langlands.Endoscopy.Tempered.DirectProduct.CharacterProductStatement`.

Every product character is computed coordinatewise: `externalCharacter ω` evaluates to
`∏ i, ω i (x i)`, `auxiliaryProduct π κ` to `∏ i, κ i zᵢ` in the coordinates of
`kernelCoordinates π`, and `whittakerCharacter U χ` to `∏ i, χ i uᵢ`.

* A character of the kernel of the product projection is determined by its values on the
  coordinate subgroups: after transport along `(kernelCoordinates π).symm` this is
  `MonoidHom.pi_ext`, which holds for families of noncommutative groups.
* Continuity follows from continuity of the coordinate maps and of finite products in `ℂˣ`.
* The tensor of auxiliary test functions transforms by the product of the inverse kernel
  characters, is locally constant because every factor is locally constant near each point,
  and its nonzero locus projects into the product of the given compact sets.
* The product transfer law is the product of the individual laws, and the change of lift
  with trivial source characters is its instance at the displacement `liftDifference`.
* The product Whittaker pair is preserved factor by factor, and for characters of the form
  `ψ ∘ sᵢ` the product of the values of `ψ` is the value of `ψ` at the sum.
-/

namespace Langlands.Endoscopy.Tempered.DirectProduct

open TraceFormula HarmonicAnalysis Filter _root_.Topology

universe b j h g u

section

variable {ι : Type b} {J : ι → Type j} [∀ i, Group (J i)]
    {H : ι → Type h} [∀ i, Group (H i)] {G : ι → Type g} [∀ i, Group (G i)]

theorem kernelCoordinates_apply_coe (π : ∀ i, J i →* H i) (z : (MonoidHom.piMap π).ker)
    (i : ι) : ((kernelCoordinates π z i : (π i).ker) : J i) = (z : ∀ i, J i) i := rfl

theorem kernelCoordinates_symm_apply_coe (π : ∀ i, J i →* H i) (z : ∀ i, (π i).ker)
    (i : ι) : (((kernelCoordinates π).symm z : (MonoidHom.piMap π).ker) : ∀ i, J i) i =
      (z i : J i) := rfl

theorem continuous_kernelCoordinates [∀ i, TopologicalSpace (J i)] (π : ∀ i, J i →* H i) :
    Continuous (kernelCoordinates π) :=
  continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

variable [Fintype ι]

theorem externalCharacter_apply (ω : ∀ i, G i →* ℂˣ) (x : ∀ i, G i) :
    externalCharacter ω x = ∏ i, ω i (x i) := by
  simp only [externalCharacter, MonoidHom.finsetProd_apply, MonoidHom.comp_apply,
    Pi.evalMonoidHom_apply]

theorem externalCharacter_mulSingle [DecidableEq ι] (ω : ∀ i, G i →* ℂˣ) (i : ι) (x : G i) :
    externalCharacter ω (Pi.mulSingle i x) = ω i x := by
  rw [externalCharacter_apply, Fintype.prod_eq_single i, Pi.mulSingle_eq_same]
  intro k hk
  rw [Pi.mulSingle_eq_of_ne hk, map_one]

theorem continuous_externalCharacter [∀ i, TopologicalSpace (G i)] (ω : ∀ i, G i →* ℂˣ)
    (hω : ∀ i, Continuous (ω i)) : Continuous (externalCharacter ω) := by
  have e : ⇑(externalCharacter ω) = fun x => ∏ i, ω i (x i) :=
    funext (externalCharacter_apply ω)
  rw [e]
  exact continuous_finsetProd _ fun i _ => (hω i).comp (continuous_apply i)

theorem auxiliaryProduct_apply (π : ∀ i, J i →* H i) (κ : ∀ i, (π i).ker →* ℂˣ)
    (z : (MonoidHom.piMap π).ker) :
    auxiliaryProduct π κ z = ∏ i, κ i (kernelCoordinates π z i) :=
  externalCharacter_apply κ (kernelCoordinates π z)

theorem auxiliaryProduct_mulSingle [DecidableEq ι] (π : ∀ i, J i →* H i)
    (κ : ∀ i, (π i).ker →* ℂˣ) (i : ι) (z : (π i).ker) :
    auxiliaryProduct π κ ((kernelCoordinates π).symm (Pi.mulSingle i z)) = κ i z := by
  change externalCharacter κ (kernelCoordinates π ((kernelCoordinates π).symm
    (Pi.mulSingle i z))) = κ i z
  rw [MulEquiv.apply_symm_apply, externalCharacter_mulSingle]

/-- A character of the kernel of the product projection equals `auxiliaryProduct π κ`
exactly when it restricts to `κ i` on the `i`-th coordinate subgroup for every `i`. -/
theorem eq_auxiliaryProduct_iff [DecidableEq ι] (π : ∀ i, J i →* H i)
    (κ : ∀ i, (π i).ker →* ℂˣ) (ρ : (MonoidHom.piMap π).ker →* ℂˣ) :
    ρ = auxiliaryProduct π κ ↔
      ∀ i z, ρ ((kernelCoordinates π).symm (Pi.mulSingle i z)) = κ i z := by
  constructor
  · rintro rfl i z
    exact auxiliaryProduct_mulSingle π κ i z
  · intro hρ
    have e : ρ.comp (kernelCoordinates π).symm.toMonoidHom = externalCharacter κ := by
      refine MonoidHom.pi_ext fun i z => ?_
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hρ, externalCharacter_mulSingle]
    refine MonoidHom.ext fun z => ?_
    calc ρ z = ρ ((kernelCoordinates π).symm (kernelCoordinates π z)) := by
          rw [MulEquiv.symm_apply_apply]
      _ = externalCharacter κ (kernelCoordinates π z) := DFunLike.congr_fun e _
      _ = auxiliaryProduct π κ z := rfl

theorem continuous_auxiliaryProduct [∀ i, TopologicalSpace (J i)] (π : ∀ i, J i →* H i)
    (κ : ∀ i, (π i).ker →* ℂˣ) (hκ : ∀ i, Continuous (κ i)) :
    Continuous (auxiliaryProduct π κ) :=
  (continuous_externalCharacter κ hκ).comp (continuous_kernelCoordinates π)

/-- The tensor `y ↦ ∏ i, f i (y i)` of auxiliary test functions is an auxiliary test
function for the product projection and the product kernel character. -/
theorem auxiliaryTest_tensor [∀ i, TopologicalSpace (J i)] [∀ i, TopologicalSpace (H i)]
    (π : ∀ i, J i →* H i) (κ : ∀ i, (π i).ker →* ℂˣ) (f : ∀ i, J i → ℂ)
    (hf : ∀ i, AuxiliaryTest (π i) (κ i) (f i)) :
    AuxiliaryTest (MonoidHom.piMap π) (auxiliaryProduct π κ) (fun y => ∏ i, f i (y i)) := by
  choose hκ hlc K hK hsupp using hf
  refine ⟨fun z y => ?_, ?_, Set.univ.pi K, isCompact_univ_pi hK, fun y hy => ?_⟩
  · change ∏ i, f i ((z : ∀ i, J i) i * y i) =
      (auxiliaryProduct π κ z : ℂ)⁻¹ * ∏ i, f i (y i)
    rw [auxiliaryProduct_apply, Units.coe_prod, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hκ i (kernelCoordinates π z i) (y i)
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hx : ∀ᶠ y in 𝓝 x, ∀ i, f i (y i) = f i (x i) :=
      eventually_all.mpr fun i =>
        ((hlc i).comp_continuous (continuous_apply i)).eventually_eq x
    filter_upwards [hx] with y hy
    exact Finset.prod_congr rfl fun i _ => hy i
  · intro i _
    exact hsupp i (y i) fun h0 => hy (Finset.prod_eq_zero (Finset.mem_univ i) h0)

/-- The pointwise product of functions satisfying the individual transfer laws satisfies the
transfer law for the product projection, the product twist and the external product of the
source characters. -/
theorem transferLaw_factorProduct (π : ∀ i, J i →* H i) (κ : ∀ i, (π i).ker →* ℂˣ)
    (θ : ∀ i, G i →* G i) (ω : ∀ i, G i →* ℂˣ) (Δ : ∀ i, J i → G i → ℂ)
    (hΔ : ∀ i, TransferLaw (π i) (κ i) (θ i) (ω i) (Δ i)) :
    TransferLaw (MonoidHom.piMap π) (auxiliaryProduct π κ) (piTwist θ)
      (externalCharacter ω) (factorProduct Δ) := by
  intro z y x δ
  change ∏ i, Δ i ((z : ∀ i, J i) i * y i) (twistedConj (θ i) (x i) (δ i)) =
    (auxiliaryProduct π κ z : ℂ)⁻¹ * (externalCharacter ω x : ℂ) * ∏ i, Δ i (y i) (δ i)
  rw [auxiliaryProduct_apply, externalCharacter_apply, Units.coe_prod, Units.coe_prod,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hΔ i (kernelCoordinates π z i) (y i) (x i) (δ i)

/-- With trivial source characters, replacing a lift `y` by another lift `y'` of the same
element and twisted conjugating `δ` multiplies the product by the inverse of the kernel
character at `y' * y⁻¹`. -/
theorem factorProduct_changeLift (π : ∀ i, J i →* H i) (κ : ∀ i, (π i).ker →* ℂˣ)
    (θ : ∀ i, G i →* G i) (Δ : ∀ i, J i → G i → ℂ)
    (hΔ : ∀ i, TransferLaw (π i) (κ i) (θ i) 1 (Δ i)) (y y' : ∀ i, J i)
    (e : MonoidHom.piMap π y' = MonoidHom.piMap π y) (x δ : ∀ i, G i) :
    factorProduct Δ y' (twistedConj (piTwist θ) x δ) =
      (auxiliaryProduct π κ (liftDifference (MonoidHom.piMap π) e) : ℂ)⁻¹ *
        factorProduct Δ y δ := by
  have hlaw := transferLaw_factorProduct π κ θ (fun _ => 1) Δ hΔ
    (liftDifference (MonoidHom.piMap π) e) y x δ
  have hy : ((liftDifference (MonoidHom.piMap π) e : (MonoidHom.piMap π).ker) :
      ∀ i, J i) * y = y' := inv_mul_cancel_right y' y
  rw [hy, externalCharacter_apply] at hlaw
  rw [hlaw]
  simp

end

section Whittaker

variable {ι : Type b} [Fintype ι] {G : ι → Type g} [∀ i, Group (G i)]

theorem whittakerCharacter_apply (U : ∀ i, Subgroup (G i)) (χ : ∀ i, U i →* ℂˣ)
    (v : Subgroup.pi Set.univ U) :
    whittakerCharacter U χ v = ∏ i, χ i (subgroupCoordinate U i v) := by
  simp only [whittakerCharacter, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]

/-- If every `θ i` preserves `(U i, χ i)`, the product twist preserves the product pair. -/
theorem preservesCharacter_piTwist (U : ∀ i, Subgroup (G i)) (χ : ∀ i, U i →* ℂˣ)
    (θ : ∀ i, G i →* G i) (hθ : ∀ i, PreservesCharacter (θ i) (U i) (χ i)) :
    PreservesCharacter (piTwist θ) (Subgroup.pi Set.univ U) (whittakerCharacter U χ) := by
  refine ⟨?_, fun v hv => ?_⟩
  · ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, true_implies, piTwist_apply]
    exact forall_congr' fun i => by rw [← Subgroup.mem_comap, (hθ i).1]
  · rw [whittakerCharacter_apply, whittakerCharacter_apply]
    exact Finset.prod_congr rfl fun i _ =>
      (hθ i).2 (subgroupCoordinate U i v) (hv i (Set.mem_univ i))

/-- For characters `χ i = ψ ∘ s i` with a common additive character `ψ`, the product
character is `ψ` of the sum of the coordinates `s i`. -/
theorem whittakerCharacter_eq_sum (U : ∀ i, Subgroup (G i)) (χ : ∀ i, U i →* ℂˣ)
    {F : Type u} [Field F] [TopologicalSpace F] (ψ : UnitaryAdditiveCharacter F)
    (s : ∀ i, U i →* Multiplicative F) (hs : ∀ i v, (χ i v : ℂ) = ψ.complex (s i v).toAdd)
    (v : Subgroup.pi Set.univ U) :
    (whittakerCharacter U χ v : ℂ) =
      ψ.complex (∑ i, (s i (subgroupCoordinate U i v)).toAdd) := by
  have hsum : ∀ (t : Finset ι) (a : ι → F),
      ψ.complex (∑ i ∈ t, a i) = ∏ i ∈ t, ψ.complex (a i) := by
    classical
    intro t a
    induction t using Finset.induction_on with
    | empty => simp
    | insert k t hk ih =>
      rw [Finset.sum_insert hk, Finset.prod_insert hk, AddChar.map_add_eq_mul, ih]
  rw [whittakerCharacter_apply, Units.coe_prod, hsum]
  exact Finset.prod_congr rfl fun i _ => hs i _

end Whittaker

/-- The character laws for twisted transfer on a finite product of twisted factors. -/
theorem characterProduct : CharacterProductStatement.{b, j, h, g, u} := by
  intro ι _ _
  refine ⟨?_, ?_⟩
  · intro J _ H _ π κ
    refine ⟨eq_auxiliaryProduct_iff π κ, ?_, ?_⟩
    · intro _ _
      exact ⟨continuous_auxiliaryProduct π κ, auxiliaryTest_tensor π κ⟩
    · intro G _ θ Δ
      exact ⟨fun ω => transferLaw_factorProduct π κ θ ω Δ, factorProduct_changeLift π κ θ Δ⟩
  · intro G _ U χ
    exact ⟨preservesCharacter_piTwist U χ, fun ψ s hs => whittakerCharacter_eq_sum U χ ψ s hs⟩

end Langlands.Endoscopy.Tempered.DirectProduct
