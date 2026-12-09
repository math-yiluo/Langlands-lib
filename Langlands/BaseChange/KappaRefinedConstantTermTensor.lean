import Langlands.AllField.Representation.Parabolic.RefinedInductionTensorNormalization
import Langlands.BaseChange.KappaConstantTermStages
import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor

/-! # Weighted product-Levi constant terms on tensor tests -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory ParabolicConstantTerm _root_.Topology
  TwistedVanDijk
open scoped BigOperators

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  (κ : Fˣ →* Circle) (hκ : Continuous κ)
  [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
  [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  integralGL_compactSpace integralGL_secondCountable

set_option quotPrecheck false in
local notation "U" => (∀ i, (S i).unipotentSubgroup F)
set_option quotPrecheck false in
local notation "K" => (∀ i : Fin B.length, standardMaximalCompact F (B.size i))
local notation "μU" => Measure.pi (fun i : Fin B.length => orbitalDescentRadicalHaar (E := F) (S i))
local notation "μK" => Measure.pi (fun i : Fin B.length => standardCompactHaar F (B.size i))
local notation "T" => LocalFieldData.ofInstances F

private def refinedKernel (g : SchwartzBruhat (B.Levi F)) (m : ∀ i, (S i).Levi F)
    (v : U) (k : K) : ℂ :=
  let a : B.Levi F := fun i => (k i).val
  let x : B.Levi F := fun i => (S i).leviEmbedding F (m i) * (v i).val
  (κ (determinant (B.leviEmbedding F a)) : ℂ) * g (a⁻¹ * x * a)

include hκ in
set_option maxHeartbeats 800000 in
private theorem integrable_refinedKernel (g : SchwartzBruhat (B.Levi F))
    (m : ∀ i, (S i).Levi F) :
    Integrable (Function.uncurry (refinedKernel F B S κ g m)) (Measure.prod μU μK) := by
  let a (k : K) : B.Levi F := fun i => (k i).val
  let x (v : U) : B.Levi F := fun i => (S i).leviEmbedding F (m i) * (v i).val
  have ha : Continuous a := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hx : IsClosedEmbedding x := by
    have he : x = Pi.map (fun i (v : (S i).unipotentSubgroup F) =>
        (S i).leviEmbedding F (m i) * v.val * 1) := by
      funext v i
      exact (mul_one _).symm
    rw [he]
    exact IsClosedEmbedding.piMap (fun i =>
      isClosedEmbedding_mul_coe_mul ((S i).isClosed_unipotentSubgroup F)
        ((S i).leviEmbedding F (m i)) 1)
  let C (p : B.Levi F × K) := ((a p.2)⁻¹ * p.1 * a p.2, p.2)
  let D (p : B.Levi F × K) := (a p.2 * p.1 * (a p.2)⁻¹, p.2)
  have hc : Continuous C :=
    (((ha.comp continuous_snd).inv.mul continuous_fst).mul (ha.comp continuous_snd)).prodMk
      continuous_snd
  have hd : Continuous D :=
    (((ha.comp continuous_snd).mul continuous_fst).mul (ha.comp continuous_snd).inv).prodMk
      continuous_snd
  have hDC : Function.LeftInverse D C := by
    intro p
    simp [C, D, mul_assoc]
  let kernel := SchwartzBruhat.compLeftInverse
    (SchwartzBruhat.tensor g (constOne : SchwartzBruhat K)) C D hc hd hDC
  have hw : IsLocallyConstant (fun p : B.Levi F × K =>
      (κ (determinant (B.leviEmbedding F (a p.2))) : ℂ)) :=
    (isLocallyConstant_circleCharacter κ hκ).comp_continuous
      (Matrix.GeneralLinearGroup.continuous_det.comp
        ((B.leviEmbeddingContinuous F).continuous.comp (ha.comp continuous_snd)))
  let φ := mulLocallyConstant hw kernel
  have he : IsClosedEmbedding (Prod.map x (id : K → K)) := hx.prodMap IsClosedEmbedding.id
  have hi : Integrable (φ ∘ Prod.map x id) (Measure.prod μU μK) :=
    (φ.continuous.comp he.continuous).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_isClosedEmbedding he)
  have hφ (z : U × K) :
      φ (Prod.map x id z) = refinedKernel F B S κ g m z.1 z.2 := by
    change (κ (determinant (B.leviEmbedding F (a z.2))) : ℂ) *
      (g ((a z.2)⁻¹ * x z.1 * a z.2) * 1) = _
    exact congrArg ((κ (determinant (B.leviEmbedding F (a z.2))) : ℂ) * ·) (mul_one _)
  exact hi.congr (ae_of_all _ hφ)

include hκ in
/-- The weighted product-Levi constant term, as a linear map to functions on the inner Levi. -/
def kappaRefinedConstantTermLinear :
    SchwartzBruhat (B.Levi F) →ₗ[ℂ] ((∀ i, (S i).Levi F) → ℂ) where
  toFun := kappaRefinedConstantTerm F B S κ
  map_add' g h := by
    funext m
    let c := ((T).refinedLeviHalfModulus B S (refinedLeviEquiv F B S m) : ℂ)
    have hi := integrable_refinedKernel F B S κ hκ g m
    have hj := integrable_refinedKernel F B S κ hκ h m
    change c * (∫ v, ∫ k, refinedKernel F B S κ (g + h) m v k ∂μK ∂μU) =
      c * (∫ v, ∫ k, refinedKernel F B S κ g m v k ∂μK ∂μU) +
        c * (∫ v, ∫ k, refinedKernel F B S κ h m v k ∂μK ∂μU)
    have he (v : U) (k : K) : refinedKernel F B S κ (g + h) m v k =
        refinedKernel F B S κ g m v k + refinedKernel F B S κ h m v k := by
      simp [refinedKernel, mul_add]
    simp_rw [he, ← mul_add]
    congr 1
    calc
      _ = ∫ z, (Function.uncurry (refinedKernel F B S κ g m) +
          Function.uncurry (refinedKernel F B S κ h m)) z ∂Measure.prod μU μK :=
        (integral_prod _ (hi.add hj)).symm
      _ = _ := (integral_add hi hj).trans
        (congrArg₂ (· + ·) (integral_prod _ hi) (integral_prod _ hj))
  map_smul' c g := by
    funext m
    let d := ((T).refinedLeviHalfModulus B S (refinedLeviEquiv F B S m) : ℂ)
    change d * (∫ v, ∫ k, refinedKernel F B S κ (c • g) m v k ∂μK ∂μU) =
      c * (d * (∫ v, ∫ k, refinedKernel F B S κ g m v k ∂μK ∂μU))
    have he (v : U) (k : K) : refinedKernel F B S κ (c • g) m v k =
        c * refinedKernel F B S κ g m v k := by
      change _ * (c * g _) = c * (_ * g _)
      exact mul_left_comm _ _ _
    simp_rw [he, integral_const_mul]
    exact mul_left_comm _ _ _

@[simp] theorem kappaRefinedConstantTermLinear_apply (g : SchwartzBruhat (B.Levi F))
    (m : ∀ i, (S i).Levi F) :
    kappaRefinedConstantTermLinear F B S κ hκ g m = kappaRefinedConstantTerm F B S κ g m := rfl

/-- The refined weighted constant term of an external tensor is the product of the
weighted normalized constant terms in the individual blocks. -/
def KappaRefinedConstantTermTensorStatement : Prop :=
  ∀ (g : ∀ i : Fin B.length, SchwartzBruhat (GeneralLinear (B.size i) F))
    (m : ∀ i, (S i).Levi F),
    kappaRefinedConstantTerm F B S κ (SchwartzBruhat.piTensor g) m =
      ∏ i, kappaParabolicConstantTerm F (S i) κ hκ (g i) (m i)

set_option maxHeartbeats 800000 in
theorem kappaRefinedConstantTermTensor : KappaRefinedConstantTermTensorStatement F B S κ hκ := by
  intro g m
  let χ := Circle.coeHom.comp κ
  let ψ (i : Fin B.length) (v : (S i).unipotentSubgroup F)
      (k : standardMaximalCompact F (B.size i)) :=
    χ (determinant k.val) * g i (k.val⁻¹ * ((S i).leviEmbedding F (m i) * v.val) * k.val)
  rw [kappaRefinedConstantTerm, LocalFieldData.refinedLeviHalfModulus_eq_prod, Units.coe_prod]
  have hblock (i : Fin B.length) :
      LocalFieldData.refinedLeviBlock B S i (refinedLeviEquiv F B S m) = m i :=
    congrFun ((refinedLeviEquiv F B S).symm_apply_apply m) i
  simp only [hblock]
  have hψ (v : U) (k : K) : refinedKernel F B S κ (SchwartzBruhat.piTensor g) m v k =
      ∏ i, ψ i (v i) (k i) := by
    let a : B.Levi F := fun i => (k i).val
    let x : B.Levi F := fun i => (S i).leviEmbedding F (m i) * (v i).val
    change χ (determinant (B.leviEmbedding F a)) * (∏ i, g i ((a i)⁻¹ * x i * a i)) = _
    rw [Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, map_prod,
      ← Finset.prod_mul_distrib]
  change (∏ i, (((LocalFieldData.ofInstances F).leviHalfModulus (S i) (m i) : ℂˣ) : ℂ)) *
    (∫ v, ∫ k, refinedKernel F B S κ (SchwartzBruhat.piTensor g) m v k ∂μK ∂μU) = _
  simp_rw [hψ]
  have hprod (v : U) :
      (∫ k : K, ∏ i, ψ i (v i) (k i) ∂μK) =
        ∏ i, ∫ k, ψ i (v i) k ∂standardCompactHaar F (B.size i) :=
    integral_fintype_prod_eq_prod (fun i k => ψ i (v i) k)
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod (fun i (v : (S i).unipotentSubgroup F) =>
    ∫ k, ψ i v k ∂standardCompactHaar F (B.size i)), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [kappaParabolicConstantTerm_apply_average]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  rw [kappaCompactAverage_apply]
  rfl

end Langlands.BaseChange
