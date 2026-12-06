import Langlands.Representation.Archimedean.ContinuousFiniteVectorsGKModule
import Langlands.Shimura.PEL.HarrisKottwitzCompactTransport
import Langlands.Shimura.PEL.HarrisKottwitzExponentialTransport

/-! # Real representations from the Harris norm-one chart -/

noncomputable section

open NumberField Algebra Langlands.Archimedean
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w j h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {J : Type j} (e : (E →+* ℝ) ≃ J)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "K" => D.archimedeanCentralizer C
local notation "U" => HarrisUnitaryGroup n J (e d)
local notation "Ku" => harrisUnitaryCompact n J (e d)
local notation "Kc" => harrisUnitaryCompact n I d
local notation "Pu" => harrisUnitaryStabilizerPair n J (e d)
local notation "Pc" => harrisUnitaryStabilizerPair n I d
local notation "P" => D.archimedeanPair C
local notation "𝔲" => HarrisUnitaryLieAlgebra n J
local notation "𝔤" => D.complexLieAlgebra
local notation "φ" => D.complexLieChartEquiv C
local notation "eK" => @harrisUnitaryCompactPlaceReindex n I J _ _ d e
local notation "eL" => @harrisUnitaryLiePlaceReindex n I J e

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem isGKModule_reindex {V : Type h} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ Ku V} {δ : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ V} (hGK : (Pu).IsGKModule ρ δ) :
    (Pc).IsGKModule (ρ.comp (eK).toMonoidHom) (δ.comp (eL).toLieHom) := by
  refine ⟨fun x => ?_, fun x ℓ => (hGK.2.1 x ℓ).comp (eK).continuous, ?_, ?_⟩
  · have : Module.Finite ℂ (FiniteVectors.orbitSpan ρ x) := hGK.1 x
    apply Submodule.finiteDimensional_of_le (S₂ := FiniteVectors.orbitSpan ρ x)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan ρ (eK k) x
  · intro γ X hγ x ℓ
    apply hGK.2.2.1 (fun t => eK (γ t)) (eL X) ?_ x ℓ
    change IsHarrisUnitaryTangent (fun t => (γ t).val) X at hγ
    change IsHarrisUnitaryTangent (fun t => (eK (γ t)).val) (eL X)
    have h₀ : γ 0 = 1 := Subtype.ext hγ.1
    refine ⟨?_, fun j a b => hγ.2 (e.symm j) a b⟩
    change (eK (γ 0)).val = 1
    rw [h₀, _root_.map_one]
    rfl
  · intro k X x
    have ha := harrisUnitaryLiePlaceReindex_adjoint e k.val X
    change eL ((Pc).ad k X) = (Pu).ad (eK k) (eL X) at ha
    change ρ (eK k) (δ (eL X) x) = δ (eL ((Pc).ad k X)) (ρ (eK k) x)
    rw [ha]
    exact hGK.2.2.2 _ _ _

variable {V : Type h} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (hn : 0 < n)
  (hpos : ∀ g : normOne D.rationalInvolution, 0 < (multiplier D.rationalInvolution g.val : ℝ))
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  (π : HarrisUnitaryGroup n J (e C.distinguished) →* (V →L[ℂ] V))

local notation "R" => transportNormOneAction σ (harrisReindexedNormOneChart D C e hpos) χ π
local notation "Fᵣ" => FiniteVectors.subrepresentation ((linearRepresentation (R)).comp (K).subtype)
local notation "Fᵤ" => FiniteVectors.subrepresentation ((linearRepresentation π).comp (Ku).subtype)
local notation "Vᵣ" => ↥(Subrepresentation.toSubmodule Fᵣ)
local notation "Vᵤ" => ↥(Subrepresentation.toSubmodule Fᵤ)
local notation "ρᵣ" => Subrepresentation.toRepresentation Fᵣ
local notation "ρᵤ" => Subrepresentation.toRepresentation Fᵤ
local notation "χ₊" => positiveScalarCharacter σ χ

/-- The two stabilizers have the same finite-vector submodule of the Hilbert space. -/
def transportNormOneFiniteEquiv : Vᵣ ≃ₗ[ℂ] Vᵤ :=
  LinearEquiv.ofEq (Subrepresentation.toSubmodule Fᵣ) (Subrepresentation.toSubmodule Fᵤ)
    (kFiniteVectors_transportNormOneAction D C e hn hpos χ π)

local notation "eV" => transportNormOneFiniteEquiv D C e hn hpos χ π

variable (s : ℂ) (δ : HarrisUnitaryLieAlgebra n J →ₗ⁅ℂ⁆
  Module.End ℂ (kFiniteVectors (linearRepresentation π) (harrisUnitaryCompact n J (e C.distinguished))))

local notation "δ₀" => extendNormOneLieAction D C s (δ.comp (eL).toLieHom)
local notation "ρ₀" => extendNormOneCompactAction D C hn χ₊ ((ρᵤ).comp (eK).toMonoidHom)

/-- Extend the finite-vector Lie action with the split scalar derivative `s`. -/
def transportNormOneLieAction : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ Vᵣ :=
  (eV).symm.lieConj.toLieHom.comp δ₀

theorem coe_transportNormOneLieAction (X : 𝔤) (x : Vᵣ) :
    (transportNormOneLieAction D C e hn hpos χ π s δ X x : V) =
      (δ (harrisReindexedUnitaryLieProjection D C e X) (eV x) : V) +
        ((φ X).factor / 2 * s) • (x : V) := rfl

private theorem transportNormOneFiniteEquiv_compact (k : K) (x : Vᵣ) :
    eV (ρᵣ k x) = ρ₀ k (eV x) := by
  apply Subtype.ext
  change R k.val (x : V) = (χ (scalarCentral σ (harrisCompactScalar D C k).val) : ℂ) •
    π (harrisReindexedCompactProjection D C e hn k).val (x : V)
  rw [transportNormOneAction_apply_compact D C e hn hpos χ π]
  rfl

set_option maxHeartbeats 1500000 in
private theorem isGKModule_transportNormOneLieAction
    (hχ : Continuous χ)
    (hχ' : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (hGK : (Pu).IsGKModule ρᵤ δ) :
    (P).IsGKModule ρᵣ (transportNormOneLieAction D C e hn hpos χ π s δ) := by
  let : Module.Finite ℚ A := D.finite_rat
  have hc : Continuous χ₊ :=
    hχ.comp (((continuous_scalarPoint σ).subtype_mk _).comp continuous_subtype_val)
  have hg := harrisNormOneGKExtension D C hn χ₊ s _ _ hc hχ'
    (isGKModule_reindex D C e hGK)
  have hK := transportNormOneFiniteEquiv_compact D C e hn hpos χ π
  have hL (X : 𝔤) (x : Vᵣ) :
      eV (transportNormOneLieAction D C e hn hpos χ π s δ X x) = δ₀ X (eV x) :=
    (eV).apply_symm_apply _
  have hK' (k : K) (x : Vᵣ) : (eV).symm (ρ₀ k (eV x)) = ρᵣ k x :=
    (congrArg (eV).symm (hK k x)).symm.trans ((eV).symm_apply_apply _)
  have hL' (X : 𝔤) (x : Vᵣ) : (eV).symm (δ₀ X (eV x)) =
      transportNormOneLieAction D C e hn hpos χ π s δ X x :=
    (congrArg (eV).symm (hL X x)).symm.trans ((eV).symm_apply_apply _)
  refine ⟨isFiniteVector_continuousFinite (α := (R).comp (K).subtype), ?_, ?_, ?_⟩
  · intro x ℓ
    have hh := hg.2.1 (eV x) (ℓ.comp (eV).symm.toLinearMap)
    change Continuous (fun k => ℓ ((eV).symm (ρ₀ k (eV x)))) at hh
    simpa only [hK'] using hh
  · intro γ X hγ x ℓ
    have hh := hg.2.2.1 γ X hγ (eV x) (ℓ.comp (eV).symm.toLinearMap)
    change HasDerivAt (fun t => ℓ ((eV).symm (ρ₀ (γ t) (eV x))))
      (ℓ ((eV).symm (δ₀ X (eV x)))) 0 at hh
    simpa only [hK', hL'] using hh
  · intro k X x
    apply (eV).injective
    rw [hK, hL, hL, hK]
    exact hg.2.2.2 _ _ _

/-- The real representation obtained from a unitary-chart action and its finite-vector
differential, with the positive scalars acting by their prescribed character. -/
def harrisNormOneRealRepresentation [CompleteSpace V]
    (hχ : Continuous χ)
    (hχ' : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (hπ : IsContinuousRepresentation π) (hirr : IsTopologicallyIrreducible π)
    (hadm : Langlands.Archimedean.IsAdmissible π Ku) (hGK : (Pu).IsGKModule ρᵤ δ)
    (hdiff : ∀ {γ : ℝ → U} {Y : 𝔲}, IsHarrisUnitaryTangent γ Y →
      ∀ x : Vᵤ, HasDerivAt (fun t => π (γ t) (x : V)) (δ Y x : V) 0) :
    RealRepresentation.{u,v,w,h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  refine
    { Space := V
      normedAddCommGroup := inferInstance
      innerProductSpace := inferInstance
      completeSpace := inferInstance
      action := R
      continuous_action := isContinuousRepresentation_transportNormOneAction σ _ χ π hχ hπ
      irreducible := (isTopologicallyIrreducible_transportNormOneAction_iff σ _ χ π).2 hirr
      admissible := isAdmissible_transportNormOneAction D C e hn hpos χ π hadm
      lie := transportNormOneLieAction D C e hn hpos χ π s δ
      isGKModule := isGKModule_transportNormOneLieAction D C e hn hpos χ π s δ hχ hχ' hGK
      differentiates := ?_ }
  intro X x
  rw [coe_transportNormOneLieAction D C e hn hpos χ π]
  exact hasDerivAt_transportNormOneAction_pointsExp D C e hpos χ π X s (x : V) _ hχ'
    (hdiff (isHarrisUnitaryTangent_expCurve _
      (harrisReindexedUnitaryLieProjection_tmul_mem_realForm D C e X)) (eV x))

end Langlands.Shimura.KottwitzReal
