import Langlands.Algebra.FiniteDimensionalLieHighestWeight
import Langlands.Representation.Archimedean.CentralWignerLemma
import Langlands.Representation.Archimedean.DolbeaultInfinitesimalCharacterStatement
import Langlands.Representation.Archimedean.HermitianExtremalInvariantsStatement
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.RealReductive.Bridge.HarrisIndexCochainFiniteness
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeStatement
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.IndexDensity
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Shimura.PEL.HarrisCoefficientCentralAction
import Langlands.Shimura.PEL.HarrisFinitePartInfinitesimalCharacterProof
import Langlands.Shimura.PEL.HarrisKottwitzSplitCharacter

/-! # Infinitesimal characters in the Harris index reduction -/

noncomputable section

open NumberField Langlands.Algebra Langlands.Archimedean
open Langlands.RealReductive Langlands.RealReductive.Bridge
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

private theorem lift_comp_lieMap {L₁ L₂ Y : Type*}
    [LieRing L₁] [LieAlgebra ℂ L₁] [LieRing L₂] [LieAlgebra ℂ L₂]
    [AddCommGroup Y] [Module ℂ Y]
    (i : L₁ →ₗ⁅ℂ⁆ L₂) (π : L₂ →ₗ⁅ℂ⁆ Module.End ℂ Y) (z : U L₁) :
    lift (π.comp i) z = lift π (LieEnvelopingEquiv.map i z) := by
  have h : lift (π.comp i) = (lift π).comp (LieEnvelopingEquiv.map i) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change lift (π.comp i) (UniversalEnvelopingAlgebra.ι ℂ x) =
      lift π (LieEnvelopingEquiv.map i (UniversalEnvelopingAlgebra.ι ℂ x))
    simp only [UniversalEnvelopingAlgebra.lift_ι_apply, LieEnvelopingEquiv.map_generator,
      LieHom.comp_apply]
  exact DFunLike.congr_fun h z

private theorem lift_eq_scalar_of_intertwines {L₁ L₂ X Y : Type*}
    [LieRing L₁] [LieAlgebra ℂ L₁] [LieRing L₂] [LieAlgebra ℂ L₂]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (i : L₁ →ₗ⁅ℂ⁆ L₂) (π₁ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ X)
    (π₂ : L₂ →ₗ⁅ℂ⁆ Module.End ℂ Y) (e : X ≃ₗ[ℂ] Y)
    (he : ∀ x v, e (π₁ x v) = π₂ (i x) (e v))
    (z : U L₁) (c : ℂ) (hc : lift π₂ (LieEnvelopingEquiv.map i z) = c • 1) :
    lift π₁ z = c • 1 := by
  apply LinearMap.ext
  intro v
  apply e.injective
  have h := envelopingAction_intertwine π₁ (π₂.comp i) e.toLinearMap he z v
  change e (lift π₁ z v) = lift (π₂.comp i) z (e v) at h
  rw [lift_comp_lieMap, hc] at h
  simpa only [LinearMap.smul_apply, Module.End.one_apply, map_smul] using h

universe u v w a h x y

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "𝔲" => HarrisUnitaryLieAlgebra n I
local notation "φ" => D.complexLieChartEquiv C
local notation "ν" => normOneLieInclusion D C
local notation "G" => D.rationalInvolution.Points ℝ

private def normOneCenterInclusion :
    Subalgebra.center ℂ (U 𝔲) →ₐ[ℂ] Subalgebra.center ℂ (U D.complexLieAlgebra) :=
  LieEnvelopingEquiv.centerMapOfComplement ν (normOneLieProjection D C) (by
    intro X Y
    apply (φ).injective
    change φ ⁅X - ν (normOneLieProjection D C X), ν Y⁆ = φ 0
    rw [LieEquiv.map_lie, map_sub, map_zero]
    have hinc (Y : 𝔲) : φ (ν Y) = harrisUnitaryLieInclusion n I Y :=
      (φ).apply_symm_apply _
    rw [hinc, hinc]
    change ⁅φ X - harrisUnitaryLieInclusion n I (harrisUnitaryLieProjection n I (φ X)),
      harrisUnitaryLieInclusion n I Y⁆ = 0
    rw [harrisLie_sub_unitaryProjection, smul_lie]
    have hz : ⁅harrisSplitCentralLieGenerator n I, harrisUnitaryLieInclusion n I Y⁆ = 0 := by
      rw [HarrisLieAlgebra.lie_def, sub_eq_zero]
      apply HarrisLieAlgebra.ext
      · exact mul_comm _ _
      · change (1 : I → Matrix (Fin n) (Fin n) ℂ) * Y.matrices = Y.matrices * 1
        rw [one_mul, mul_one]
    rw [hz, smul_zero])

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  [Module.Finite ℚ A]

local notation "S" => harrisNormOneRealReductive D C
local notation "ξ" => (ℂ ⊗[L] W)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- On the norm-one group a central element distinguishes the two actions when the
infinitesimal character differs from the dual coefficient character. -/
theorem harrisNormOneIndexCentralScalars
    (hirr : IsIrreducibleCoefficient D ρ)
    {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (P : RealRepresentation.{u,v,w,h} D C)
    (hP : HasCentralCharacter D.rationalInvolution P.linearAction χ⁻¹)
    (hoff : ¬ HasDualInfinitesimalCharacter D C ρ P)
    (eL : (S).complexLieAlgebra ≃ₗ⁅ℂ⁆ 𝔲)
    {X : Type x} [AddCommGroup X] [Module ℂ X]
    {Y : Type y} [AddCommGroup Y] [Module ℂ Y]
    (dπ : (S).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ X)
    (dF : (S).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Y)
    (eπ : X ≃ₗ[ℂ] P.finitePart.toSubmodule) (eF : Y ≃ₗ[ℂ] ξ)
    (hπ : ∀ Z v, eπ (dπ Z v) = P.lie (ν (eL Z)) (eπ v))
    (hF : ∀ Z v, eF (dF Z v) = D.coefficientLie ρ (ν (eL Z)) (eF v)) :
    ∃ (z : Subalgebra.center ℂ (U (S).complexLieAlgebra)) (cF cπ : ℂ),
      cπ ≠ cF ∧ lift (dualLieRepresentation dF) z = cF • 1 ∧ lift dπ z = cπ • 1 := by
  classical
  have hdiff := mt
    (hasDualInfinitesimalCharacter_iff_normOne_of_centralCharacter D C ρ χ P hirr hχ hP).mpr hoff
  unfold HasCommonInfinitesimalCharacter at hdiff
  obtain ⟨z, hz⟩ := not_forall.mp hdiff
  let zG := normOneCenterInclusion D C z
  have hm : LieEnvelopingEquiv.map ν z.val = zG.val := rfl
  obtain ⟨cπ, hcπ⟩ := harrisFinitePartInfinitesimalCharacter D C χ⁻¹ P hP zG.val zG.property
  have hcπ' : lift P.lie zG.val = cπ • 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hcπ
  obtain ⟨cF, hcF⟩ := D.coefficientLie_central_scalar C ρ hirr (tr_mem_envelopingCenter zG.property)
  have hcF' : lift (coefficientDualLie D ρ) zG.val = cF • 1 :=
    contragredient_scalar_of_tr_scalar (D.coefficientLie ρ) zG.val cF hcF
  have hne : cπ ≠ cF := by
    intro heq
    apply hz
    refine ⟨cF, ?_, ?_⟩
    · rw [lift_comp_lieMap, hm, hcF']
    · rw [lift_comp_lieMap, hm, hcπ', heq]
  let eZ := LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping eL)
  let zS := eZ.symm z
  let i := (ν).comp eL.toLieHom
  have hmap : LieEnvelopingEquiv.map i zS.val = zG.val := by
    have hZ : LieEnvelopingEquiv.map eL.toLieHom zS.val = z.val :=
      congrArg Subtype.val (eZ.apply_symm_apply z)
    rw [show i = (ν).comp eL.toLieHom from rfl, ← LieEnvelopingEquiv.map_comp,
      AlgHom.comp_apply, hZ, hm]
  have hdual (Z : (S).complexLieAlgebra) (f : Module.Dual ℂ Y) :
      eF.symm.dualMap (dualLieRepresentation dF Z f) =
        coefficientDualLie D ρ (i Z) (eF.symm.dualMap f) := by
    apply LinearMap.ext
    intro v
    change -f (dF Z (eF.symm v)) = -f (eF.symm (D.coefficientLie ρ (ν (eL Z)) v))
    have hh := hF Z (eF.symm v)
    rw [eF.apply_symm_apply] at hh
    rw [← hh, eF.symm_apply_apply]
  exact ⟨zS, cF, cπ, hne,
    lift_eq_scalar_of_intertwines i _ _ eF.symm.dualMap hdual zS.val cF (by rwa [hmap]),
    lift_eq_scalar_of_intertwines i _ _ eπ hπ zS.val cπ (by rwa [hmap])⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The Dolbeault infinitesimal-character criterion forces the Harris index to vanish
when a central element acts by different scalars on the module and the dual coefficient. -/
theorem harrisNormOneDolbeaultIndex_eq_zero
    (hX3 : DolbeaultInfinitesimalCharacterStatement.{w,w,x,y,y})
    (hconn : (S).IsConnectedRealPoints)
    {X : Type x} [AddCommGroup X] [Module ℂ X]
    {Y : Type y} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (H : HermitianGrading (S).harishChandraPair)
    (κ : Representation ℂ (S).maximalCompact X)
    (dπ : (S).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ X)
    (dF : (S).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Y)
    (hGK : (S).harishChandraPair.IsGKModule κ dπ)
    (hadm : IsAdmissibleGKModule κ)
    (σK : Representation ℂ (S).maximalCompact (H.minusInvariants (dualLieRepresentation dF)))
    (σ : (S).kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (H.minusInvariants (dualLieRepresentation dF)))
    (hK : (S).IsKTypeDifferential σK σ)
    (hσ : ∀ Z (f : H.minusInvariants (dualLieRepresentation dF)),
      (σ Z f).val = dualLieRepresentation dF (Z : (S).complexLieAlgebra) f.val)
    (hcov : ∀ k Z f, σK k (σ Z f) = σ ((S).harishChandraPair.kAdLieHom k Z) (σK k f))
    (z : Subalgebra.center ℂ (U (S).complexLieAlgebra)) (cF cπ : ℂ)
    (hne : cπ ≠ cF) (hcF : lift (dualLieRepresentation dF) z = cF • 1)
    (hcπ : lift dπ z = cπ • 1) :
    H.dolbeaultIndex κ dπ σK σ = 0 := by
  have hAd (k : (S).maximalCompact) : (S).harishChandraPair.envelopingAd k z.val = z.val :=
    innerTypeEnvelopingCenter _ _ (S) (connectedRealPointsInnerType _ _ (S) hconn)
      k.val z.val z.property
  have hbij : Function.Bijective ⇑(lift dπ z.val - cF • (1 : Module.End ℂ X)) := by
    rw [hcπ, ← sub_smul]
    change Function.Bijective (fun v : X => (cπ - cF) • v)
    exact IsUnit.smul_bijective (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
  let T := H.minusInvariants (dualLieRepresentation dF)
  have hvan := (hX3 H (dualLieRepresentation dF) σK σ T.subtype T.injective_subtype hσ
    (fun Z hZ f => ((H.mem_minusInvariants_iff (dualLieRepresentation dF)).mp f.property)
      ⟨Z, hZ⟩)).2
    hcov z.val cF z.property hAd hcF κ dπ hGK.2.2.2 hbij
  exact hvan.2 (fun q => finiteDimensional_dolbeaultCochains hadm
    (fun v l => ((S).continuous_apply_complexAdjoint l v).comp continuous_subtype_val)
    H hK.1 q)

end Langlands.Shimura.KottwitzReal
