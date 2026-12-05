import Langlands.Shimura.PEL.HarrisTaylorCMDeRhamBetti
import Langlands.Shimura.PEL.HarrisTaylorCMBettiTransport
import Langlands.Shimura.PEL.HarrisTaylorCMBettiLevelCohomology
import Langlands.Cohomology.CompactScalarExtensionNaturality

/-! # Transporter naturality of the de Rham description of complexified Betti cohomology

For a transporter `b : V ⟶ U` of small levels with ordinary element `a`, the map
`(z, g) ↦ (z, g a)` of ball covers lies over the transporter map of the double quotients
`cmHarrisComplexPoints`. It induces pullbacks of equivariant forms
(`cmHarrisFormComplexPullback`), of equivariant locally constant functions, and of the ball
model of the Betti sheaf (`cmHarrisBallLocalSystemPullback`). The last one corresponds to the
Library's transporter map `cmHarrisLocalSystemPushforwardMap`
(`cmHarrisBallLocalSystemIso_hom_pushforwardMap`).
`cmHarrisComplexBettiDeRhamEquiv_naturality` shows that `cmHarrisComplexBettiDeRhamEquiv`
carries the complexified Betti pullback `cmHarrisBettiPullback` to the map induced by the
pullback of forms.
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
  (hpos : ∀ a : HarrisRealGroup (r + 1) (E →+* ℝ) C.distinguished,
    0 < (AlgebraInvolution.multiplier
      (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished) a : ℝˣ).val)

local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "ιf" => D.rationalInvolution.finiteAdelicDiagonal
local notation "Ball" => harrisNegativeBallSet r
local notation "elt" => ((cmHarrisInverseOppositeLevel D).map b).element
local notation "σb" => (cmHarrisComplexPointTower D C).map b

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem continuous_mul_transporterElement : Continuous fun g : Gf => g * elt :=
  continuous_id.mul continuous_const

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The ball cover lift of the transporter, `(z, g) ↦ (z, g a)`, lies over the transporter map. -/
theorem prodMap_comp_cmHarrisBallProjection :
    prodMap (s := Ball) (continuous_mul_transporterElement D b) ≫ cmHarrisBallProjection D C U =
      cmHarrisBallProjection D C V ≫ σb := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact cmHarrisComplexProjection_transportLift D C b
    (show C.Domain from harrisBallDomainMap (r := r) (E →+* ℝ) C.distinguished x.1, x.2)

/-- The label at level `U` of a label `(γ, k)` at level `V`: `(γ, a⁻¹ k a)`. -/
def cmHarrisCoverLabelTransport (x : CMHarrisCoverGroup D V) : CMHarrisCoverGroup D U :=
  (x.1, ⟨elt⁻¹ * (x.2 : Gf) * elt, ((cmHarrisInverseOppositeLevel D).map b).respects _ x.2.2⟩)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem actRT_cmHarrisCoverLabelTransport (x : CMHarrisCoverGroup D V) (t₁ t₂ : Gf)
    (h : actRT (CMHarrisCoverGroup D V) Gf x t₁ t₂) :
    actRT (CMHarrisCoverGroup D U) Gf (cmHarrisCoverLabelTransport D b x) (t₁ * elt)
      (t₂ * elt) := by
  change t₂ * elt = ιf x.1 * (t₁ * elt) * (elt⁻¹ * (x.2 : Gf) * elt)⁻¹
  change t₂ = ιf x.1 * t₁ * (x.2 : Gf)⁻¹ at h
  rw [h]
  group

section Forms

variable {Vc : Type} [NormedAddCommGroup Vc] [NormedSpace ℂ Vc]
  (ρF : D.rationalInvolution.similitudes →* (Vc →L[ℂ] Vc))

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem cmHarrisCover_hlab (x : CMHarrisCoverGroup D V) (t₁ t₂ : Gf)
    (h : actRT (CMHarrisCoverGroup D V) Gf x t₁ t₂) :
    ∃ y : CMHarrisCoverGroup D U,
      actRT (CMHarrisCoverGroup D U) Gf y (t₁ * elt) (t₂ * elt) ∧
      actInv (cmHarrisCoverAction D C V hpos) x = actInv (cmHarrisCoverAction D C U hpos) y ∧
      actCoeff (cmHarrisCoverCoefficient D V ρF) x = actCoeff (cmHarrisCoverCoefficient D U ρF) y :=
  ⟨cmHarrisCoverLabelTransport D b x, actRT_cmHarrisCoverLabelTransport D b x t₁ t₂ h, rfl, rfl⟩

/-- Pullback of equivariant smooth forms along the transporter `b`, as a cochain map into the
degreewise direct image. -/
def cmHarrisFormComplexPullback :
    cmHarrisFormComplex D C U hpos ρF ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) σb).mapHomologicalComplex _).obj
        (cmHarrisFormComplex D C V hpos ρF) :=
  formComplexPullback (isOpen_harrisNegativeBallSet r) (cmHarrisBallProjection D C U)
    (actInv (cmHarrisCoverAction D C U hpos)) (actCoeff (cmHarrisCoverCoefficient D U ρF))
    (actRT (CMHarrisCoverGroup D U) Gf) (cmHarrisBallProjection_rel D C U hpos)
    (fun γ => (isSmoothAction_cmHarrisCoverAction D C U hpos).smooth γ⁻¹)
    (cmHarrisBallProjection D C V) (actInv (cmHarrisCoverAction D C V hpos))
    (actCoeff (cmHarrisCoverCoefficient D V ρF)) (actRT (CMHarrisCoverGroup D V) Gf)
    (cmHarrisBallProjection_rel D C V hpos) (continuous_mul_transporterElement D b) σb
    (prodMap_comp_cmHarrisBallProjection D C b) (cmHarrisCover_hlab D C b hpos ρF)
    (fun γ => (isSmoothAction_cmHarrisCoverAction D C V hpos).smooth γ⁻¹)

/-- Pullback of equivariant locally constant functions along the transporter `b`. -/
def cmHarrisLocallyConstantSheafPullback :
    cmHarrisLocallyConstantSheaf D C U hpos ρF ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) σb).obj
        (cmHarrisLocallyConstantSheaf D C V hpos ρF) :=
  locallyConstantSheafPullback (cmHarrisBallProjection D C U)
    (actInv (cmHarrisCoverAction D C U hpos)) (actCoeff (cmHarrisCoverCoefficient D U ρF))
    (actRT (CMHarrisCoverGroup D U) Gf) (cmHarrisBallProjection_rel D C U hpos)
    (cmHarrisBallProjection D C V) (actInv (cmHarrisCoverAction D C V hpos))
    (actCoeff (cmHarrisCoverCoefficient D V ρF)) (actRT (CMHarrisCoverGroup D V) Gf)
    (cmHarrisBallProjection_rel D C V hpos) (continuous_mul_transporterElement D b) σb
    (prodMap_comp_cmHarrisBallProjection D C b) (cmHarrisCover_hlab D C b hpos ρF)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The pullback of forms lies over the pullback of locally constant functions. -/
theorem cmHarrisFormResolution_comp_pullback :
    (cmHarrisFormResolution D C U hpos ρF).f 0 ≫ (cmHarrisFormComplexPullback D C b hpos ρF).f 0 =
      cmHarrisLocallyConstantSheafPullback D C b hpos ρF ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) σb).map
          ((cmHarrisFormResolution D C V hpos ρF).f 0) :=
  resolution_comp_formComplexPullback (isOpen_harrisNegativeBallSet r)
    (cmHarrisBallProjection D C U)
    (actInv (cmHarrisCoverAction D C U hpos)) (actCoeff (cmHarrisCoverCoefficient D U ρF))
    (actRT (CMHarrisCoverGroup D U) Gf) (cmHarrisBallProjection_rel D C U hpos)
    (fun γ => (isSmoothAction_cmHarrisCoverAction D C U hpos).smooth γ⁻¹)
    (cmHarrisBallProjection D C V) (actInv (cmHarrisCoverAction D C V hpos))
    (actCoeff (cmHarrisCoverCoefficient D V ρF)) (actRT (CMHarrisCoverGroup D V) Gf)
    (cmHarrisBallProjection_rel D C V hpos) (continuous_mul_transporterElement D b) σb
    (prodMap_comp_cmHarrisBallProjection D C b) (cmHarrisCover_hlab D C b hpos ρF)
    (fun γ => (isSmoothAction_cmHarrisCoverAction D C V hpos).smooth γ⁻¹)

end Forms

section Betti

variable {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- Pullback along the transporter `b` of the ball model of the Betti sheaf. -/
def cmHarrisBallLocalSystemPullback :
    cmHarrisBallLocalSystem D C U ρ hpos ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) σb).obj (cmHarrisBallLocalSystem D C V ρ hpos) :=
  ObjectProperty.homMk (LocalSectionDescent.pullbackHom (cmHarrisBallProjection D C U)
    (locallyConstant _ K W) (actRel (cmHarrisCoverAction D C U hpos))
    (fun x _ _ => (cmHarrisRationalAction D ρ x.1).toLinearMap)
    (cmHarrisBallProjection D C V) (locallyConstant _ K W) (actRel (cmHarrisCoverAction D C V hpos))
    (fun x _ _ => (cmHarrisRationalAction D ρ x.1).toLinearMap)
    (prodMap (s := Ball) (continuous_mul_transporterElement D b)) σb
    (prodMap_comp_cmHarrisBallProjection D C b)
    (fun _ _ _ _ hf => hf.comp_continuous (Continuous.subtype_mk
      ((prodMap (s := Ball) (continuous_mul_transporterElement D b)).hom.continuous.comp
        continuous_subtype_val) _))
    (fun x _ _ h => ⟨cmHarrisCoverLabelTransport D b x,
      ⟨h.1, actRT_cmHarrisCoverLabelTransport D b x _ _ h.2⟩, rfl⟩))

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- The identification of the ball model with `cmHarrisLocalSystem` carries the ball pullback to
the Library's transporter map `cmHarrisLocalSystemPushforwardMap`. -/
theorem cmHarrisBallLocalSystemIso_hom_pushforwardMap :
    (cmHarrisBallLocalSystemIso D C U ρ hpos).hom ≫ cmHarrisLocalSystemPushforwardMap D C ρ b =
      cmHarrisBallLocalSystemPullback D C b hpos ρ ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) σb).map
          (cmHarrisBallLocalSystemIso D C V ρ hpos).hom := by
  apply ObjectProperty.hom_ext
  have hsw : (NatIso.ofComponents (G := cmHarrisLocalSystemPresheaf D C ρ U)
      (fun O => (cmHarrisBallLocalSectionsEquiv D C U ρ hpos O.unop).toModuleIso)
      (fun _ => rfl)).hom ≫ cmHarrisLocalPresheafPullback D C ρ b =
      (cmHarrisBallLocalSystemPullback D C b hpos ρ).hom ≫
        (TopCat.Presheaf.pushforward (ModuleCat.{0} K) σb).map
          (NatIso.ofComponents (G := cmHarrisLocalSystemPresheaf D C ρ V)
            (fun O => (cmHarrisBallLocalSectionsEquiv D C V ρ hpos O.unop).toModuleIso)
            (fun _ => rfl)).hom := by
    ext O f
    apply Subtype.ext
    funext q
    rfl
  change (NatIso.ofComponents (G := cmHarrisLocalSystemPresheaf D C ρ U)
      (fun O => (cmHarrisBallLocalSectionsEquiv D C U ρ hpos O.unop).toModuleIso)
      (fun _ => rfl)).hom ≫
      toSheafify (Opens.grothendieckTopology (cmHarrisComplexPoints D C U))
        (cmHarrisLocalSystemPresheaf D C ρ U) ≫ (cmHarrisLocalSystemPushforwardMap D C ρ b).hom =
    (cmHarrisBallLocalSystemPullback D C b hpos ρ).hom ≫
      (TopCat.Presheaf.pushforward (ModuleCat.{0} K) σb).map
        ((NatIso.ofComponents (G := cmHarrisLocalSystemPresheaf D C ρ V)
          (fun O => (cmHarrisBallLocalSectionsEquiv D C V ρ hpos O.unop).toModuleIso)
          (fun _ => rfl)).hom ≫
        toSheafify (Opens.grothendieckTopology (cmHarrisComplexPoints D C V))
          (cmHarrisLocalSystemPresheaf D C ρ V))
  rw [cmHarrisLocalSystemPushforwardMap_fac, ← Category.assoc, hsw, Functor.map_comp,
    Category.assoc]

section Complex

variable [Algebra K ℂ]

local notation "ρF" => cmHarrisComplexCoefficientAction D ρ

open Langlands.Cohomology.CompactScalarExtension Langlands.Cohomology.CompactDirectSum
  Langlands.Cohomology.CompactScalarExtensionNaturality
  Langlands.Cohomology.TopologicalDerivedSections Langlands.Cohomology.CompactScalarExtensionMap

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The inclusion `W → ι → ℂ` commutes with the transporter pullbacks. -/
theorem cmHarrisBallInclusion_pullback :
    cmHarrisBallInclusion D C U ρ hpos ≫
        resPushforward (K := K) σb (cmHarrisLocallyConstantSheafPullback D C b hpos ρF) =
      cmHarrisBallLocalSystemPullback D C b hpos ρ ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) σb).map
          (cmHarrisBallInclusion D C V ρ hpos) := by
  apply ObjectProperty.hom_ext
  ext O f
  apply Subtype.ext
  funext x
  rfl

omit [IsCMField F] [IsScalarTower ℚ F A] in
set_option maxHeartbeats 1000000 in
/-- **Transporter naturality.** For a division algebra, the isomorphism
`cmHarrisComplexBettiDeRhamEquiv` carries the complexified Betti pullback along a transporter
`b : V ⟶ U` to the map induced on the cohomology of global forms by the pullback of forms along
`(z, g) ↦ (z, g a)`. -/
theorem cmHarrisComplexBettiDeRhamEquiv_naturality (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (n : ℕ) :
    (cmHarrisComplexBettiDeRhamEquiv D C V ρ hpos hdiv n).toLinearMap ∘ₗ
        LinearMap.baseChange ℂ (cmHarrisBettiPullback D C ρ b n).hom =
      (HomologicalComplex.homologyMap
        (sectionsPushforwardMap ℂ σb (cmHarrisFormComplexPullback D C b hpos ρF)) n).hom ∘ₗ
        (cmHarrisComplexBettiDeRhamEquiv D C U ρ hpos hdiv n).toLinearMap := by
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
  have := quasiIso_cmHarrisFormResolution D C U hpos ρF hdiv
  have := quasiIso_cmHarrisFormResolution D C V hpos ρF hdiv
  have hnat := baseChangeMap_naturality σb (cmHarrisFormResolution D C U hpos ρF)
    (cmHarrisFormResolution D C V hpos ρF)
    (fun i k => isZero_ordinaryCohomology_cmHarrisFormSheaf D C U hpos ρF hdiv i k)
    (fun i k => isZero_ordinaryCohomology_cmHarrisFormSheaf D C V hpos ρF hdiv i k)
    (cmHarrisLocallyConstantSheafPullback D C b hpos ρF) (cmHarrisFormComplexPullback D C b hpos ρF)
    (cmHarrisFormResolution_comp_pullback D C b hpos ρF) (cmHarrisBallInclusion D C U ρ hpos)
    (cmHarrisBallInclusion D C V ρ hpos) (cmHarrisBallLocalSystemPullback D C b hpos ρ)
    (cmHarrisBallInclusion_pullback D C b hpos ρ) n
  have hiso : cmHarrisBettiPullback D C ρ b n ≫
      (ordinaryCohomology (cmHarrisComplexPoints D C V) K n).map
        (cmHarrisBallLocalSystemIso D C V ρ hpos).inv =
      (ordinaryCohomology (cmHarrisComplexPoints D C U) K n).map
        (cmHarrisBallLocalSystemIso D C U ρ hpos).inv ≫
        cohomologyPushforwardMap K σb n (cmHarrisBallLocalSystemPullback D C b hpos ρ) := by
    rw [cmHarrisBettiPullback]
    erw [cohomologyPushforwardMap_naturality_right, cohomologyPushforwardMap_naturality_left]
    congr 1
    rw [Iso.eq_inv_comp, ← Category.assoc, cmHarrisBallLocalSystemIso_hom_pushforwardMap,
      Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  refine LinearMap.ext fun t => TensorProduct.inductionOn t (fun l x => ?_)
    (fun t₁ t₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
  have e₁ := congrArg (fun g => g.hom x) hiso
  have e₂ := LinearMap.congr_fun hnat (l ⊗ₜ[K]
    ((ordinaryCohomology (cmHarrisComplexPoints D C U) K n).map
      (cmHarrisBallLocalSystemIso D C U ρ hpos).inv).hom x)
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at e₂
  change baseChangeMap (cmHarrisBallInclusion D C V ρ hpos) n
      (Langlands.Cohomology.CompactScalarExtensionMap.resRho _ _ n)
      (l ⊗ₜ[K] ((ordinaryCohomology (cmHarrisComplexPoints D C V) K n).map
        (cmHarrisBallLocalSystemIso D C V ρ hpos).inv).hom
        ((cmHarrisBettiPullback D C ρ b n).hom x)) = _
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁
  erw [e₁]
  exact e₂

end Complex

end Betti

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
