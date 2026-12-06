import Langlands.Shimura.PEL.HarrisTaylorCMFullDeRhamBetti
import Langlands.Shimura.PEL.HarrisTaylorCMDeRhamNaturality

/-! # Naturality of the translated ball de Rham comparison

A small-level transporter acts on the translated ball cover by right translation in the
finite coordinate. Pullback on this cover induces the transporter map on the complexified
Betti cohomology under the comparison with global equivariant forms.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Sheaf.Equivariant SmoothFormDescent SmoothFormComplex
  SmoothFormExactness LocallyConstantScalarDecomposition
open scoped Classical

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {U V : SmallCMLevel D} (b : V ⟶ U)

local notation "Ball" => harrisNegativeBallSet r
local notation "T" => CMHarrisBallTransverse D C
local notation "BΓ" U => CMHarrisFullCoverGroup D C U
local notation "elt" => ((cmHarrisInverseOppositeLevel D).map b).element
local notation "σb" => (cmHarrisComplexPointTower D C).map b
local notation "θb" => fun t : T => (t.1, t.2 * elt)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem continuous_cmHarrisFullTransverseTransport : Continuous θb :=
  continuous_fst.prodMk ((continuous_mul_transporterElement D b).comp continuous_snd)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The transporter lifts to right translation on the finite coordinate of the cover. -/
theorem prodMap_comp_cmHarrisFullCoverProjection :
    prodMap (s := Ball) (continuous_cmHarrisFullTransverseTransport D C b) ≫
        cmHarrisFullCoverProjection D C U = cmHarrisFullCoverProjection D C V ≫ σb := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact cmHarrisComplexProjection_transportLift D C b (cmHarrisFullCoverDomainPoint D C x)

/-- Transport conjugates the finite level part of a label and keeps the change of frame. -/
def cmHarrisFullCoverLabelTransport (a : BΓ V) : BΓ U :=
  (cmHarrisCoverLabelTransport D b a.1, a.2)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem actRT_cmHarrisFullCoverLabelTransport (a : BΓ V) (t₁ t₂ : T)
    (h : actRT (BΓ V) T a t₁ t₂) :
    actRT (BΓ U) T (cmHarrisFullCoverLabelTransport D C b a) (θb t₁) (θb t₂) := by
  have hr := congrArg (fun t : T => t.1) (show t₂ = a • t₁ from h)
  have hf := congrArg (fun t : T => t.2) (show t₂ = a • t₁ from h)
  exact Prod.ext hr (actRT_cmHarrisCoverLabelTransport D b a.1 _ _ hf)

section Forms

variable {Vc : Type} [NormedAddCommGroup Vc] [NormedSpace ℂ Vc]
  (ρF : D.rationalInvolution.similitudes →* (Vc →L[ℂ] Vc))

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem cmHarrisFullCover_hlab (a : BΓ V) (t₁ t₂ : T)
    (h : actRT (BΓ V) T a t₁ t₂) :
    ∃ a' : BΓ U,
      actRT (BΓ U) T a' (θb t₁) (θb t₂) ∧
      actInv (cmHarrisFullCoverAction D C V) a = actInv (cmHarrisFullCoverAction D C U) a' ∧
      actCoeff (cmHarrisFullCoverCoefficient D C V ρF) a =
        actCoeff (cmHarrisFullCoverCoefficient D C U ρF) a' :=
  ⟨cmHarrisFullCoverLabelTransport D C b a,
    actRT_cmHarrisFullCoverLabelTransport D C b a t₁ t₂ h, rfl, rfl⟩

/-- Pullback of equivariant smooth forms along the transporter `b`, as a cochain map into the
degreewise direct image. -/
def cmHarrisFullFormComplexPullback :
    cmHarrisFullFormComplex D C U ρF ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) σb).mapHomologicalComplex _).obj
        (cmHarrisFullFormComplex D C V ρF) :=
  formComplexPullback (isOpen_harrisNegativeBallSet r) (cmHarrisFullCoverProjection D C U)
    (actInv (cmHarrisFullCoverAction D C U)) (actCoeff (cmHarrisFullCoverCoefficient D C U ρF))
    (actRT (BΓ U) T) (cmHarrisFullCoverProjection_rel D C U)
    (fun γ => (isSmoothAction_cmHarrisFullCoverAction D C U).smooth γ⁻¹)
    (cmHarrisFullCoverProjection D C V) (actInv (cmHarrisFullCoverAction D C V))
    (actCoeff (cmHarrisFullCoverCoefficient D C V ρF)) (actRT (BΓ V) T)
    (cmHarrisFullCoverProjection_rel D C V) (continuous_cmHarrisFullTransverseTransport D C b) σb
    (prodMap_comp_cmHarrisFullCoverProjection D C b) (cmHarrisFullCover_hlab D C b ρF)
    (fun γ => (isSmoothAction_cmHarrisFullCoverAction D C V).smooth γ⁻¹)

/-- Pullback of equivariant locally constant functions along the transporter `b`. -/
def cmHarrisFullLocallyConstantSheafPullback :
    cmHarrisFullLocallyConstantSheaf D C U ρF ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) σb).obj
        (cmHarrisFullLocallyConstantSheaf D C V ρF) :=
  locallyConstantSheafPullback (cmHarrisFullCoverProjection D C U)
    (actInv (cmHarrisFullCoverAction D C U)) (actCoeff (cmHarrisFullCoverCoefficient D C U ρF))
    (actRT (BΓ U) T) (cmHarrisFullCoverProjection_rel D C U)
    (cmHarrisFullCoverProjection D C V) (actInv (cmHarrisFullCoverAction D C V))
    (actCoeff (cmHarrisFullCoverCoefficient D C V ρF)) (actRT (BΓ V) T)
    (cmHarrisFullCoverProjection_rel D C V) (continuous_cmHarrisFullTransverseTransport D C b) σb
    (prodMap_comp_cmHarrisFullCoverProjection D C b) (cmHarrisFullCover_hlab D C b ρF)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The pullback of forms lies over the pullback of locally constant functions. -/
theorem cmHarrisFullFormResolution_comp_pullback :
    (cmHarrisFullFormResolution D C U ρF).f 0 ≫ (cmHarrisFullFormComplexPullback D C b ρF).f 0 =
      cmHarrisFullLocallyConstantSheafPullback D C b ρF ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) σb).map
          ((cmHarrisFullFormResolution D C V ρF).f 0) :=
  resolution_comp_formComplexPullback (isOpen_harrisNegativeBallSet r)
    (cmHarrisFullCoverProjection D C U)
    (actInv (cmHarrisFullCoverAction D C U)) (actCoeff (cmHarrisFullCoverCoefficient D C U ρF))
    (actRT (BΓ U) T) (cmHarrisFullCoverProjection_rel D C U)
    (fun γ => (isSmoothAction_cmHarrisFullCoverAction D C U).smooth γ⁻¹)
    (cmHarrisFullCoverProjection D C V) (actInv (cmHarrisFullCoverAction D C V))
    (actCoeff (cmHarrisFullCoverCoefficient D C V ρF)) (actRT (BΓ V) T)
    (cmHarrisFullCoverProjection_rel D C V) (continuous_cmHarrisFullTransverseTransport D C b) σb
    (prodMap_comp_cmHarrisFullCoverProjection D C b) (cmHarrisFullCover_hlab D C b ρF)
    (fun γ => (isSmoothAction_cmHarrisFullCoverAction D C V).smooth γ⁻¹)

end Forms

section Betti

variable {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- Pullback along the transporter `b` of the ball model of the Betti sheaf. -/
def cmHarrisFullLocalSystemPullback :
    cmHarrisFullLocalSystem D C U ρ ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) σb).obj (cmHarrisFullLocalSystem D C V ρ) :=
  ObjectProperty.homMk (LocalSectionDescent.pullbackHom (cmHarrisFullCoverProjection D C U)
    (locallyConstant _ K W) (actRel (cmHarrisFullCoverAction D C U))
    (fun x _ _ => (cmHarrisRationalAction D ρ x.1.1).toLinearMap)
    (cmHarrisFullCoverProjection D C V) (locallyConstant _ K W) (actRel (cmHarrisFullCoverAction D C V))
    (fun x _ _ => (cmHarrisRationalAction D ρ x.1.1).toLinearMap)
    (prodMap (s := Ball) (continuous_cmHarrisFullTransverseTransport D C b)) σb
    (prodMap_comp_cmHarrisFullCoverProjection D C b)
    (fun _ _ _ _ hf => hf.comp_continuous (Continuous.subtype_mk
      ((prodMap (s := Ball) (continuous_cmHarrisFullTransverseTransport D C b)).hom.continuous.comp
        continuous_subtype_val) _))
    (fun x _ _ h => ⟨cmHarrisFullCoverLabelTransport D C b x,
      ⟨h.1, actRT_cmHarrisFullCoverLabelTransport D C b x _ _ h.2⟩, rfl⟩))

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- The identification with the translated ball sheaf commutes with the transporter map. -/
theorem cmHarrisFullLocalSystemIso_inv_pushforwardMap :
    cmHarrisLocalSystemPushforwardMap D C ρ b ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) σb).map
          (cmHarrisFullLocalSystemIso D C V ρ).inv =
      (cmHarrisFullLocalSystemIso D C U ρ).inv ≫
        cmHarrisFullLocalSystemPullback D C b ρ := by
  let eU := cmHarrisLocalSystemPresheafIso D C ρ U
  let eV := cmHarrisLocalSystemPresheafIso D C ρ V
  let Fσ := TopCat.Presheaf.pushforward (ModuleCat.{0} K) σb
  have hsw : cmHarrisLocalPresheafPullback D C ρ b ≫
        Fσ.map (cmHarrisFullLocalPresheafIso D C V ρ).hom =
      (cmHarrisFullLocalPresheafIso D C U ρ).hom ≫
        (cmHarrisFullLocalSystemPullback D C b ρ).hom := by
    ext O f
    apply Subtype.ext
    funext x
    rfl
  apply ObjectProperty.hom_ext
  change (cmHarrisLocalSystemPushforwardMap D C ρ b).hom ≫
        Fσ.map (eV.hom ≫ (cmHarrisFullLocalPresheafIso D C V ρ).hom) =
      (eU.hom ≫ (cmHarrisFullLocalPresheafIso D C U ρ).hom) ≫
        (cmHarrisFullLocalSystemPullback D C b ρ).hom
  rw [← cancel_epi eU.inv, ← Category.assoc, ← Category.assoc, eU.inv_hom_id_assoc]
  have hfac : eU.inv ≫ (cmHarrisLocalSystemPushforwardMap D C ρ b).hom =
      cmHarrisLocalPresheafPullback D C ρ b ≫ Fσ.map eV.inv :=
    cmHarrisLocalSystemPushforwardMap_fac D C ρ b
  rw [hfac, Category.assoc, ← Functor.map_comp, eV.inv_hom_id_assoc, hsw]

section Complex

variable [Algebra K ℂ]

local notation "ρF" => cmHarrisComplexCoefficientAction D ρ

open Langlands.Cohomology.CompactScalarExtension Langlands.Cohomology.CompactDirectSum
  Langlands.Cohomology.CompactScalarExtensionNaturality
  Langlands.Cohomology.TopologicalDerivedSections Langlands.Cohomology.CompactScalarExtensionMap

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The inclusion `W → ι → ℂ` commutes with the transporter pullbacks. -/
theorem cmHarrisFullInclusion_pullback :
    cmHarrisFullInclusion D C U ρ ≫
        resPushforward (K := K) σb (cmHarrisFullLocallyConstantSheafPullback D C b ρF) =
      cmHarrisFullLocalSystemPullback D C b ρ ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) σb).map
          (cmHarrisFullInclusion D C V ρ) := by
  apply ObjectProperty.hom_ext
  ext O f
  apply Subtype.ext
  funext x
  rfl

omit [IsCMField F] [IsScalarTower ℚ F A] in
set_option maxHeartbeats 1000000 in
/-- **Transporter naturality.** For a division algebra, the isomorphism
`cmHarrisFullComplexBettiDeRhamEquiv` carries the complexified Betti pullback along a transporter
`b : V ⟶ U` to the map induced on the cohomology of global forms by the pullback of forms along
`(z, t, g) ↦ (z, t, g a)`. -/
theorem cmHarrisFullComplexBettiDeRhamEquiv_naturality (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (n : ℕ) :
    (cmHarrisFullComplexBettiDeRhamEquiv D C V ρ hdiv n).toLinearMap ∘ₗ
        LinearMap.baseChange ℂ (cmHarrisBettiPullback D C ρ b n).hom =
      (HomologicalComplex.homologyMap
        (sectionsPushforwardMap ℂ σb (cmHarrisFullFormComplexPullback D C b ρF)) n).hom ∘ₗ
        (cmHarrisFullComplexBettiDeRhamEquiv D C U ρ hdiv n).toLinearMap := by
  have : CompactSpace ((cmHarrisComplexPointTower D C).obj U) :=
    compactSpace_cmHarrisComplexPoints D C U hdiv
  have : CompactSpace ((cmHarrisComplexPointTower D C).obj V) :=
    compactSpace_cmHarrisComplexPoints D C V hdiv
  have : T2Space ((cmHarrisComplexPointTower D C).obj U) := t2Space_cmHarrisComplexPoints D C U
    (Classical.choice (cmHarrisCompactComponents D C U hdiv))
  have : T2Space ((cmHarrisComplexPointTower D C).obj V) := t2Space_cmHarrisComplexPoints D C V
    (Classical.choice (cmHarrisCompactComponents D C V hdiv))
  have : CompactSpace (cmHarrisComplexPoints D C U) := compactSpace_cmHarrisComplexPoints D C U hdiv
  have : CompactSpace (cmHarrisComplexPoints D C V) := compactSpace_cmHarrisComplexPoints D C V hdiv
  have : T2Space (cmHarrisComplexPoints D C U) := t2Space_cmHarrisComplexPoints D C U
    (Classical.choice (cmHarrisCompactComponents D C U hdiv))
  have : T2Space (cmHarrisComplexPoints D C V) := t2Space_cmHarrisComplexPoints D C V
    (Classical.choice (cmHarrisCompactComponents D C V hdiv))
  have := quasiIso_cmHarrisFullFormResolution D C U ρF hdiv
  have := quasiIso_cmHarrisFullFormResolution D C V ρF hdiv
  have hnat := baseChangeMap_naturality σb (cmHarrisFullFormResolution D C U ρF)
    (cmHarrisFullFormResolution D C V ρF)
    (fun i k => isZero_ordinaryCohomology_cmHarrisFullFormSheaf D C U ρF hdiv i k)
    (fun i k => isZero_ordinaryCohomology_cmHarrisFullFormSheaf D C V ρF hdiv i k)
    (cmHarrisFullLocallyConstantSheafPullback D C b ρF) (cmHarrisFullFormComplexPullback D C b ρF)
    (cmHarrisFullFormResolution_comp_pullback D C b ρF) (cmHarrisFullInclusion D C U ρ)
    (cmHarrisFullInclusion D C V ρ) (cmHarrisFullLocalSystemPullback D C b ρ)
    (cmHarrisFullInclusion_pullback D C b ρ) n
  have hiso : cmHarrisBettiPullback D C ρ b n ≫
      (ordinaryCohomology (cmHarrisComplexPoints D C V) K n).map
        (cmHarrisFullLocalSystemIso D C V ρ).inv =
      (ordinaryCohomology (cmHarrisComplexPoints D C U) K n).map
        (cmHarrisFullLocalSystemIso D C U ρ).inv ≫
        cohomologyPushforwardMap K σb n (cmHarrisFullLocalSystemPullback D C b ρ) := by
    rw [cmHarrisBettiPullback]
    erw [cohomologyPushforwardMap_naturality_right, cohomologyPushforwardMap_naturality_left]
    rw [cmHarrisFullLocalSystemIso_inv_pushforwardMap]
  refine LinearMap.ext fun t => TensorProduct.inductionOn t (fun l x => ?_)
    (fun t₁ t₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
  have e₁ := congrArg (fun g => g.hom x) hiso
  have e₂ := LinearMap.congr_fun hnat (l ⊗ₜ[K]
    ((ordinaryCohomology (cmHarrisComplexPoints D C U) K n).map
      (cmHarrisFullLocalSystemIso D C U ρ).inv).hom x)
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at e₂
  change baseChangeMap (cmHarrisFullInclusion D C V ρ) n
      (Langlands.Cohomology.CompactScalarExtensionMap.resRho _ _ n)
      (l ⊗ₜ[K] ((ordinaryCohomology (cmHarrisComplexPoints D C V) K n).map
        (cmHarrisFullLocalSystemIso D C V ρ).inv).hom
        ((cmHarrisBettiPullback D C ρ b n).hom x)) = _
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁
  erw [e₁]
  exact e₂

end Complex

end Betti

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
