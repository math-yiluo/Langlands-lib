import Langlands.Endoscopy.Tempered.BlockExtensionStatement
import Langlands.Endoscopy.Tempered.ExtensionDeterminationProof

/-! # Paired extensions on a finite product, determined factor by factor

The scalar multiple `p • ⨂ᵢ Bᵢ` of factor extensions is an extension of the external tensor
product. On product tests its weighted twisted character is the product of the matched values,
so `ExtensionDeterminationStatement` on the product group identifies it with the given paired
extension at every class of nonzero weight. -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange
open scoped TensorProduct

universe b m j v

section TensorExtension

variable {ι : Type b} {H : ι → Type m} [∀ i, Group (H i)]
  {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The scalar multiple `p • ⨂ᵢ Bᵢ` of the tensor product of factor extensions, as an
extension of the external tensor product for an automorphism acting factor by factor. -/
def tensorExtension (θ : ∀ i, H i ≃* H i) (η : (∀ i, H i) ≃* (∀ i, H i))
    (hη : ∀ g i, η g i = θ i (g i)) (π : ∀ i, Representation ℂ (H i) (V i))
    (B : ∀ i, Extension (θ i) (π i)) (p : ℂˣ) :
    Extension η (FiniteTensor.external π) :=
  Representation.Equiv.mk
    ((PiTensorProduct.congr fun i => (B i).toLinearEquiv).trans (LinearEquiv.smulOfUnit p))
    (fun g => by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro x
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.trans_apply, FiniteTensor.external_tprod,
        PiTensorProduct.congr_tprod, LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply,
        Units.smul_def, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, map_smul]
      have hx : ∀ i, (B i).toLinearEquiv (π i (g i) (x i)) =
          π i (η g i) ((B i).toLinearEquiv (x i)) := fun i => by
        rw [hη]
        exact LinearMap.congr_fun ((B i).isIntertwining' (g i)) (x i)
      simp only [hx])

/-- The underlying linear map of `tensorExtension` is `p • PiTensorProduct.map B`. -/
theorem tensorExtension_toLinearMap (θ : ∀ i, H i ≃* H i) (η : (∀ i, H i) ≃* (∀ i, H i))
    (hη : ∀ g i, η g i = θ i (g i)) (π : ∀ i, Representation ℂ (H i) (V i))
    (B : ∀ i, Extension (θ i) (π i)) (p : ℂˣ) :
    (tensorExtension θ η hη π B p).toLinearMap =
      (p : ℂ) • PiTensorProduct.map fun i => (B i).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [tensorExtension, LinearMap.compMultilinearMap_apply, Representation.Equiv.coe_toLinearMap,
    Representation.Equiv.mk_apply, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
    LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply, LinearMap.smul_apply,
    PiTensorProduct.map_tprod, Units.smul_def]
  rfl

end TensorExtension

/-- `BlockExtensionStatement` follows from `ExtensionDeterminationStatement` for the product
group, its product measure and the external tensor products. -/
theorem blockExtension_of_extensionDetermination
    (hdet : ExtensionDeterminationStatement.{max b m, max b v, j}) :
    BlockExtensionStatement.{b, m, j, v} := by
  intro ι _ _ r H _ _ _ _ _ _ _ _ _ μ _ θ η hη hηc hηn J _ V _ _ π ha hirr hne c p A B Match
    hMatch hprod hres hother
  let C : ∀ a, Extension η (FiniteTensor.external (π a)) := fun a =>
    tensorExtension θ η hη (π a) (B a) (p a)
  have hC : ∀ a, (C a).toLinearMap =
      (p a : ℂ) • PiTensorProduct.map fun i => (B a i).toLinearMap :=
    fun a => tensorExtension_toLinearMap θ η hη (π a) (B a) (p a)
  have hirr' : ∀ a, (FiniteTensor.external (π a)).IsIrreducible := fun a => by
    have : ∀ i, (π a i).IsIrreducible := hirr a
    exact FiniteTensor.isIrreducible_external (π a)
      (fun i φ => (admissibleSchur_scalarEndomorphism _ (ha a i) (hirr a i) φ).exists)
  have htest : ∀ f ∈ Set.range (SchwartzBruhat.piTensor (X := H)),
      extensionCharacter (Measure.pi μ) (fun a => FiniteTensor.external (π a))
        (fun a => FiniteTensor.isAdmissible_external (π a) (ha a)) c A f =
      extensionCharacter (Measure.pi μ) (fun a => FiniteTensor.external (π a))
        (fun a => FiniteTensor.isAdmissible_external (π a) (ha a)) c C f := by
    rintro _ ⟨f, rfl⟩
    choose t ht using fun i => hMatch i (f i)
    rw [hprod f t ht]
    have hsplit : ∀ a, ∏ i, twistedDistribution (μ i) (π a i) (ha a i) (B a i).toLinearMap (f i) =
        twistedDistribution (μ r) (π a r) (ha a r) (B a r).toLinearMap (f r) *
          ∏ i ∈ Finset.univ.erase r, t i := by
      intro a
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      exact hother i (Finset.ne_of_mem_erase hi) a (f i) (t i) (ht i)
    have hprodC : ∀ a, twistedDistribution (Measure.pi μ) (FiniteTensor.external (π a))
        (FiniteTensor.isAdmissible_external (π a) (ha a))
          (PiTensorProduct.map fun i => (B a i).toLinearMap) (SchwartzBruhat.piTensor f) =
        ∏ i, twistedDistribution (μ i) (π a i) (ha a i) (B a i).toLinearMap (f i) := fun a =>
      twistedDistribution_external_piTensor μ (π a) (ha a) _ f
    simp only [extensionCharacter, LinearMap.sum_apply, LinearMap.smul_apply, hC,
      twistedDistribution_smul, hprodC, hsplit, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ r), ← hres (f r) (t r) (ht r),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  intro a hca
  have hAC : A a = C a := hdet (Measure.pi μ) η hηc hηn (fun a => FiniteTensor.external (π a))
    (fun a => FiniteTensor.isAdmissible_external (π a) (ha a)) hirr' hne c A C _
    SchwartzBruhat.span_piTensor htest a hca
  have hA : (A a).toLinearMap = (p a : ℂ) • PiTensorProduct.map fun i => (B a i).toLinearMap := by
    rw [hAC]
    exact hC a
  refine ⟨hA, fun ω Ω hΩ hω x => ?_⟩
  have hfix : Ω ∘ₗ PiTensorProduct.map (fun i => (B a i).toLinearMap) = Ω := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      PiTensorProduct.map_tprod, hΩ]
    exact Finset.prod_congr rfl fun i _ => hω i (y i)
  have h := LinearMap.congr_fun hA x
  change A a x = _ at h
  rw [h, LinearMap.smul_apply, map_smul, smul_eq_mul, ← LinearMap.comp_apply, hfix]

/-- Proof of `BlockExtensionStatement`, through `extensionDetermination`. -/
theorem blockExtension : BlockExtensionStatement.{b, m, j, v} :=
  blockExtension_of_extensionDetermination extensionDetermination.{max b m, max b v, j}

end Langlands.Endoscopy.Tempered
