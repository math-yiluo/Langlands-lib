import Langlands.Analysis.ContinuousCharacterReal
import Langlands.Shimura.PEL.HarrisKottwitzNormOneGKExtension
import Langlands.Shimura.PEL.HarrisKottwitzNormOneAction

/-! # The compact action of the extended Harris Hilbert representation -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

section ScalarCharacter

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- Restrict a full central character to the positive split scalars. -/
def positiveScalarCharacter (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) :
    positiveRealScalars →* ℂˣ :=
  χ.comp
    { toFun := fun r => scalarCentral σ r.val
      map_one' := Subtype.ext ((scalarPoint σ).map_one)
      map_mul' := fun r r' => Subtype.ext ((scalarPoint σ).map_mul r.val r'.val) }

theorem continuous_positiveScalarCharacter [Module.Finite ℚ A]
    {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ} (hχ : Continuous χ) :
    Continuous (positiveScalarCharacter σ χ) :=
  hχ.comp (((continuous_scalarPoint σ).subtype_mk _).comp continuous_subtype_val)

theorem exists_hasDerivAt_scalarCharacter [Module.Finite ℚ A]
    (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) (hχ : Continuous χ) :
    ∃ s : ℂ, HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0 := by
  let ψ := positiveScalarCharacter σ χ
  have hexp : Continuous positiveRealScalarExp := by
    apply Continuous.subtype_mk
    rw [Units.continuous_iff]
    exact ⟨Real.continuous_exp, Real.continuous_exp.inv₀ Real.exp_ne_zero⟩
  have hadd (t u : ℝ) : positiveRealScalarExp (t + u) =
      positiveRealScalarExp t * positiveRealScalarExp u :=
    Subtype.ext (Units.ext (Real.exp_add t u))
  let φ (t : ℝ) : ℂ := ψ (positiveRealScalarExp t)
  have hφ : Continuous φ :=
    Units.continuous_val.comp ((continuous_positiveScalarCharacter σ hχ).comp hexp)
  obtain ⟨s, hs⟩ := ContinuousCharacterReal.exists_eq_exp hφ
    (by simp only [φ, positiveRealScalarExp_zero, _root_.map_one, Units.val_one])
    (fun t u => by simp only [φ, hadd, _root_.map_mul, Units.val_mul])
  change ∃ s : ℂ, HasDerivAt φ s 0
  rw [show φ = fun t : ℝ => Complex.exp (s * t) from funext hs]
  exact ⟨s, by simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul s).cexp⟩

end ScalarCharacter

variable {E : Type u} {F : Type v} {A : Type w}
  [fieldE : Field E] [numberFieldE : NumberField E] [totallyRealE : IsTotallyReal E]
  [fieldF : Field F] [numberFieldF : NumberField F] [totallyComplexF : IsTotallyComplex F]
  [algebraEF : Algebra E F] [quadraticEF : IsQuadraticExtension E F]
  [ringA : Ring A] [algebraEA : Algebra E A] [algebraFA : Algebra F A]
  [towerEFA : IsScalarTower E F A]
  [algebraQA : Algebra ℚ A] [towerQEA : IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "σm" => harrisArchimedeanInvolution n I d
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "Gm" => HarrisRealGroup n I d
local notation "G₁" => ↥(normOne σ)
local notation "K" => D.archimedeanCentralizer C
local notation "Kc" => harrisUnitaryCompact n I d
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "e" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "ι" => (harrisNormOnePairInclusion D C).groupHom

theorem harrisCompactScalar_val (k : K) :
    (harrisCompactScalar D C k).val = scale σ k.val := by
  apply Units.ext
  exact congrArg (fun r : ℝˣ => √|(r : ℝ)|)
    (C.realSimilitudesEquiv_multiplier D.totallyRealBasis k.val)

private theorem harrisRealChart_scalarPoint (r : ℝˣ) :
    e (scalarPoint σ r) = harrisSplitCentralScalar n I d r := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (C.realMatrixEquiv D.totallyRealBasis).commutes (r : ℝ)
  · exact C.realSimilitudesEquiv_multiplier D.totallyRealBasis (scalarPoint σ r)

theorem harrisCompactProjection_inclusion (hn : 0 < n) (k : K) :
    (ι (harrisCompactProjection D C hn k)).val = (normalized σ k.val).val := by
  apply (e).injective
  let k₀ := harrisCompactProjection D C hn k
  have hi : e (ι k₀).val = (σm).unitaryInclusion k₀.val :=
    congrArg Subtype.val ((κ).apply_symm_apply (harrisUnitaryCompactInclusion n I d k₀))
  rw [hi]
  let r := scale σ k.val
  let f : G ≃* Gm := e
  have hr : harrisAbsMultiplierRoot n I d (κ k).val = r := harrisCompactScalar_val D C k
  change (σm).unitaryInclusion (harrisKInfinityUnitaryProjection n I d hn (κ k)).val =
    f ((scalarPoint σ r)⁻¹ * k.val)
  rw [harrisKInfinityUnitaryProjection_inclusion, hr, f.map_mul, f.map_inv]
  exact congrArg (fun x : Gm => x⁻¹ * f k.val) (harrisRealChart_scalarPoint D C r).symm

/-- Include the norm-one matrix stabilizer into the actual norm-one group. -/
def harrisNormOneCompactHom : Kc →* G₁ :=
  ((K).subtype.comp ι).codRestrict (normOne σ) fun k => by
    change (multiplier σ (ι k).val) ^ 2 = 1
    have hi : e (ι k).val = (σm).unitaryInclusion k.val :=
      congrArg Subtype.val ((κ).apply_symm_apply (harrisUnitaryCompactInclusion n I d k))
    have hν : multiplier σ (ι k).val = 1 :=
      (C.realSimilitudesEquiv_multiplier D.totallyRealBasis (ι k).val).symm.trans
        (congrArg (σm).multiplier hi)
    rw [hν, one_pow]

theorem continuous_harrisNormOneCompactHom : Continuous (harrisNormOneCompactHom D C) :=
  (continuous_subtype_val.comp (continuous_actualUnitaryPairInclusion D C)).subtype_mk _

@[simp] theorem harrisNormOneCompactHom_projection (hn : 0 < n) (k : K) :
    harrisNormOneCompactHom D C (harrisCompactProjection D C hn k) =
      normalized σ k.val :=
  Subtype.ext (harrisCompactProjection_inclusion D C hn k)

@[simp] theorem harrisCompactProjection_normOneInclusion (hn : 0 < n) (k : Kc) :
    harrisCompactProjection D C hn (ι k) = k := by
  change harrisKInfinityUnitaryProjection n I d hn
    (κ ((κ).symm (harrisUnitaryCompactInclusion n I d k))) = k
  rw [MulEquiv.apply_symm_apply, harrisKInfinityUnitaryProjection_compactInclusion]

section CompactAction

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1000000

variable {V : Type h} [normedV : NormedAddCommGroup V] [spaceV : NormedSpace ℂ V]

local notation "asLinear" =>
  (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom : (V →L[ℂ] V) →* Module.End ℂ V)

local notation "extendAction" => @extendNormOneAction A ringA algebraQA σ V normedV spaceV

/-- The extended action on the actual stabilizer in scalar and norm-one coordinates. -/
theorem extendNormOneAction_stabilizer_apply
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* (V →L[ℂ] V))
    (hn : 0 < n) (k : K) (x : V) :
    extendAction χ π k.val x =
      (χ (scalarCentral σ (harrisCompactScalar D C k).val) : ℂ) •
        π (harrisNormOneCompactHom D C (harrisCompactProjection D C hn k)) x := by
  rw [extendNormOneAction_apply, smul_apply, harrisCompactScalar_val,
    harrisNormOneCompactHom_projection]

/-- The compact matrix action obtained from a bounded action on the actual norm-one group. -/
def harrisNormOneCompactAction (π : G₁ →* (V →L[ℂ] V)) : Representation ℂ Kc V :=
  (asLinear).comp (π.comp (harrisNormOneCompactHom D C))

/-- Restrict the extended bounded action to the actual Harris stabilizer. -/
def harrisExtendedStabilizerAction (χ : Subgroup.center G →* ℂˣ)
    (π : G₁ →* (V →L[ℂ] V)) : Representation ℂ K V :=
  (asLinear).comp ((extendAction χ π).comp (K).subtype)

local notation "extK" =>
  @harrisExtendedStabilizerAction E F A fieldE numberFieldE totallyRealE fieldF numberFieldF
    totallyComplexF algebraEF quadraticEF ringA algebraEA algebraFA towerEFA algebraQA
    towerQEA n D Φ C V normedV spaceV

local notation "normK" =>
  @harrisNormOneCompactAction E F A fieldE numberFieldE totallyRealE fieldF numberFieldF
    totallyComplexF algebraEF quadraticEF ringA algebraEA algebraFA towerEFA algebraQA
    towerQEA n D Φ C V normedV spaceV

local notation "extendedCompact" =>
  @extendNormOneCompactAction E F A fieldE numberFieldE totallyRealE fieldF numberFieldF
    totallyComplexF algebraEF quadraticEF ringA algebraEA algebraFA towerEFA algebraQA
    towerQEA n D Φ C V inferInstance inferInstance

theorem extendNormOneAction_compactAction
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* (V →L[ℂ] V)) (hn : 0 < n) :
    extK χ π = extendedCompact hn (positiveScalarCharacter σ χ) (normK π) := by
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro x
  exact extendNormOneAction_stabilizer_apply D C χ π hn k x

private theorem extendNormOneAction_compactInclusion_apply
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* (V →L[ℂ] V)) (k : Kc) (x : V) :
    extK χ π (ι k) x = normK π k x :=
  congrArg (fun T : V →L[ℂ] V => T x)
    (extendNormOneAction_apply_normOne (V := V) σ χ π (harrisNormOneCompactHom D C k))

theorem orbitSpan_extendNormOneAction
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* (V →L[ℂ] V)) (hn : 0 < n) (x : V) :
    FiniteVectors.orbitSpan (extK χ π) x = FiniteVectors.orbitSpan (normK π) x := by
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨k, rfl⟩
  · rw [extendNormOneAction_compactAction (V := V) D C χ π hn]
    exact Submodule.smul_mem _ _ (FiniteVectors.action_mem_orbitSpan (normK π) _ x)
  · change normK π k x ∈ FiniteVectors.orbitSpan (extK χ π) x
    rw [← extendNormOneAction_compactInclusion_apply (V := V) D C χ π k x]
    exact FiniteVectors.action_mem_orbitSpan (extK χ π) (ι k) x

theorem finitePart_extendNormOneAction
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* (V →L[ℂ] V)) (hn : 0 < n) :
    (FiniteVectors.subrepresentation (extK χ π)).toSubmodule =
      (FiniteVectors.subrepresentation (normK π)).toSubmodule := by
  ext x
  change Module.Finite ℂ (FiniteVectors.orbitSpan (extK χ π) x) ↔
    Module.Finite ℂ (FiniteVectors.orbitSpan (normK π) x)
  rw [orbitSpan_extendNormOneAction (V := V) D C χ π hn]

theorem isAdmissible_extendNormOneAction
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* (V →L[ℂ] V))
    (hπ : IsAdmissibleGKModule (normK π)) :
    Langlands.Archimedean.IsAdmissible (extendAction χ π) K := by
  intro m η hη
  have := hπ m (η.comp ι) (hη.comp (continuous_actualUnitaryPairInclusion D C))
  let restrict : Langlands.Archimedean.intertwiners (extendAction χ π) K m η →ₗ[ℂ]
      gkIntertwiners (normK π) m (η.comp ι) :=
    Submodule.inclusion (by
      intro T hT k x
      exact (hT (ι k) x).trans
        (extendNormOneAction_compactInclusion_apply (V := V) D C χ π k (T x)))
  exact Module.Finite.of_injective restrict (Submodule.inclusion_injective _)

/-- The extended Hilbert action has the prescribed compact action and the same finite
vectors as the norm-one action. Admissibility of the norm-one compact action suffices for
admissibility of the extension. -/
def HarrisNormOneHilbertCompactActionStatement
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* (V →L[ℂ] V)) (hn : 0 < n) : Prop :=
  extK χ π = extendedCompact hn (positiveScalarCharacter σ χ) (normK π) ∧
    (FiniteVectors.subrepresentation (extK χ π)).toSubmodule =
      (FiniteVectors.subrepresentation (normK π)).toSubmodule ∧
    (IsAdmissibleGKModule (normK π) →
      Langlands.Archimedean.IsAdmissible (extendAction χ π) K)

theorem harrisNormOneHilbertCompactAction
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* (V →L[ℂ] V)) (hn : 0 < n) :
    HarrisNormOneHilbertCompactActionStatement D C χ π hn :=
  ⟨extendNormOneAction_compactAction D C χ π hn, finitePart_extendNormOneAction D C χ π hn,
    isAdmissible_extendNormOneAction D C χ π⟩

end CompactAction

end Langlands.Shimura.KottwitzReal
