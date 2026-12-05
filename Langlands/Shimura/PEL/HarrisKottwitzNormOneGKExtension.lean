import Langlands.Shimura.PEL.HarrisKottwitzNormOneGK
import Langlands.Shimura.PEL.HarrisKottwitzTangentProjection
import Langlands.Shimura.Unitary.HarrisPositiveSimilitudes
import Langlands.Shimura.Unitary.SimilitudeCentralScalarDerivative

/-! # Extension of Harris Harish-Chandra modules from norm one -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "K" => D.archimedeanCentralizer C
local notation "Km" => harrisKInfinity n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "Gm" => HarrisRealGroup n I d
local notation "P" => D.archimedeanPair C
local notation "Pc" => harrisUnitaryStabilizerPair n I d
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "φ" => D.complexLieChartEquiv C
local notation "pL" => harrisUnitaryLieProjection n I
local notation "rν" => harrisAbsMultiplierRoot n I d
local notation "z" => harrisSplitCentralScalar n I d

/-- The positive scalar coordinate of the stabilizer in the real matrix chart. -/
def harrisCompactScalar : K →* positiveRealScalars :=
  let r := (rν).comp ((Km).subtype.comp (κ).toMonoidHom)
  r.codRestrict positiveRealScalars fun k => by
    change 0 < √|(((κ k).val.val.2 : ℝˣ) : ℝ)|
    exact Real.sqrt_pos.mpr (abs_pos.mpr (Units.ne_zero _))

/-- The projection of the stabilizer to the norm-one matrix stabilizer. -/
def harrisCompactProjection (hn : 0 < n) : K →* Kc :=
  (harrisKInfinityUnitaryProjection n I d hn).comp (κ).toMonoidHom

private theorem continuous_harrisStabilizerChart : Continuous (κ) :=
  continuous_induced_rng.mpr
    ((harrisRealChartHomeomorph D C).continuous.comp continuous_subtype_val)

theorem continuous_harrisCompactScalar : Continuous (harrisCompactScalar D C) :=
  ((continuous_harrisAbsMultiplierRoot n I d).comp
    (continuous_subtype_val.comp (continuous_harrisStabilizerChart D C))).subtype_mk _

theorem continuous_harrisCompactProjection (hn : 0 < n) :
    Continuous (harrisCompactProjection D C hn) := by
  have hm : Continuous (harrisKInfinityUnitaryProjection n I d hn) := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    have he (k : Km) : (harrisKInfinityUnitaryProjection n I d hn k).val.val =
        ((z ((rν) k.val))⁻¹ * k.val).val.1 := by
      have h := congrArg (fun g : Gm => g.val.1)
        (harrisKInfinityUnitaryProjection_inclusion n I d hn k)
      exact h
    change Continuous fun k : Km => (harrisKInfinityUnitaryProjection n I d hn k).val.val
    simp only [he]
    have hr : Continuous (fun k : Km => (rν) k.val) :=
      (continuous_harrisAbsMultiplierRoot n I d).comp continuous_subtype_val
    have hz : Continuous (fun k : Km => z ((rν) k.val)) :=
      (continuous_harrisSplitCentralScalar n I d).comp hr
    exact continuous_fst.comp (continuous_subtype_val.comp (hz.inv.mul continuous_subtype_val))
  exact hm.comp (continuous_harrisStabilizerChart D C)

variable {V : Type h} [AddCommGroup V] [Module ℂ V]

/-- Extend the norm-one stabilizer action with a character of the positive scalars. -/
def extendNormOneCompactAction (hn : 0 < n) (χ : positiveRealScalars →* ℂˣ)
    (ρ : Representation ℂ Kc V) : Representation ℂ K V where
  toFun k := (χ (harrisCompactScalar D C k) : ℂ) • ρ (harrisCompactProjection D C hn k)
  map_one' := by simp
  map_mul' k k' := by simp only [map_mul, Units.val_mul, smul_mul_smul_comm]

/-- Extend the norm-one Lie action with the split-centre generator acting as `s`. -/
def extendNormOneLieAction (s : ℂ) (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V) :
    D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V where
  toFun X := π (pL (φ X)) + ((φ X).factor / 2 * s) • 1
  map_add' X Y := by
    rw [map_add (φ), map_add (pL), map_add π]
    change π (pL (φ X)) + π (pL (φ Y)) + (((φ X).factor + (φ Y).factor) / 2 * s) • 1 = _
    rw [add_div, add_mul, add_smul]
    abel
  map_smul' c X := by
    rw [map_smul (φ), map_smul (pL), map_smul π]
    change c • π (pL (φ X)) + ((c * (φ X).factor) / 2 * s) • 1 = _
    rw [mul_div_assoc, mul_assoc, smul_add, smul_smul]
    rfl
  map_lie' {X Y} := by
    have hf : (φ ⁅X, Y⁆).factor = 0 := by
      rw [LieEquiv.map_lie, HarrisLieAlgebra.lie_def]
      change (φ X).factor * (φ Y).factor - (φ Y).factor * (φ X).factor = 0
      rw [mul_comm (φ X).factor, sub_self]
    rw [hf, zero_div, zero_mul, zero_smul, add_zero, LieEquiv.map_lie, LieHom.map_lie,
      LieHom.map_lie]
    simp only [add_lie, lie_add, smul_lie, lie_smul]
    simp only [LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self, smul_zero, add_zero]

private theorem compactScalar_hasDerivAt (hn : 0 < n) {χ : positiveRealScalars →* ℂˣ}
    {s : ℂ} (hχ : HasDerivAt (fun t => (χ (positiveRealScalarExp t) : ℂ)) s 0)
    {γ : ℝ → K} {X : D.complexLieAlgebra} (hγ : (P).IsTangent γ X) :
    HasDerivAt (fun t => (χ (harrisCompactScalar D C (γ t)) : ℂ)) ((φ X).factor / 2 * s) 0 := by
  let a (t : ℝ) : ℝ := ((harrisCompactScalar D C (γ t)).val : ℝ)
  have h0 : γ 0 = 1 := hγ.1
  have ha0 : a 0 = 1 := by simp [a, h0]
  have ha : HasDerivAt a ((φ X).factor.re / 2) 0 :=
    (harrisNormOneTangentProjection D C hn γ X hγ).2
  have hl := ha.log ((ha0.trans_ne one_ne_zero))
  rw [ha0, div_one] at hl
  have hc := hχ.scomp_of_eq 0 hl (by rw [ha0, Real.log_one])
  have hf : ((φ X).factor.re : ℂ) = (φ X).factor := by
    obtain ⟨_, Y, rfl, _⟩ := hγ
    rw [CentralSimpleUnitaryData.complexLieChartEquiv_tmul, one_smul,
      HarrisLieAlgebra.factor_mk, Complex.ofReal_re]
  have he (t : ℝ) : positiveRealScalarExp (Real.log (a t)) = harrisCompactScalar D C (γ t) := by
    apply Subtype.ext
    apply Units.ext
    exact Real.exp_log (harrisCompactScalar D C (γ t)).property
  simpa only [Function.comp_def, he, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat,
    hf] using hc

/-- Extension of the Harish-Chandra module with a continuous positive scalar
character and its differential. -/
def HarrisNormOneGKExtensionStatement (hn : 0 < n) (χ : positiveRealScalars →* ℂˣ) (s : ℂ)
    (ρ : Representation ℂ Kc V) (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  Continuous χ →
  HasDerivAt (fun t => (χ (positiveRealScalarExp t) : ℂ)) s 0 →
  (Pc).IsGKModule ρ π →
  (P).IsGKModule (extendNormOneCompactAction D C hn χ ρ) (extendNormOneLieAction D C s π)

theorem harrisNormOneGKExtension (hn : 0 < n) (χ : positiveRealScalars →* ℂˣ) (s : ℂ)
    (ρ : Representation ℂ Kc V) (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V) :
    HarrisNormOneGKExtensionStatement D C hn χ s ρ π := by
  intro hc hdiff hGK
  obtain ⟨hfin, hcont, htan, hcov⟩ := hGK
  let p := harrisCompactProjection D C hn
  let c (k : K) : ℂ := χ (harrisCompactScalar D C k)
  refine ⟨fun v => ?_, fun v ℓ => ?_, fun γ X hγ v ℓ => ?_, fun k X v => ?_⟩
  · have hle : FiniteVectors.orbitSpan (extendNormOneCompactAction D C hn χ ρ) v ≤
        FiniteVectors.orbitSpan ρ v := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change c k • ρ (p k) v ∈ FiniteVectors.orbitSpan ρ v
      exact (FiniteVectors.orbitSpan ρ v).smul_mem _ (FiniteVectors.action_mem_orbitSpan ρ _ v)
    have : Module.Finite ℂ (FiniteVectors.orbitSpan ρ v) := hfin v
    exact Submodule.finiteDimensional_of_le hle
  · change Continuous (fun k => ℓ (c k • ρ (p k) v))
    simp only [map_smul, smul_eq_mul]
    exact (Units.continuous_val.comp (hc.comp (continuous_harrisCompactScalar D C))).mul
      ((hcont v ℓ).comp (continuous_harrisCompactProjection D C hn))
  · have hproj : (Pc).IsTangent (fun t => p (γ t)) (pL (φ X)) :=
      (harrisNormOneTangentProjection D C hn γ X hγ).1
    have hp := htan _ _ hproj v ℓ
    have hs := compactScalar_hasDerivAt D C hn hdiff hγ
    have h0 : γ 0 = 1 := hγ.1
    have hc0 : c (γ 0) = 1 := by simp [c, h0]
    have hp0 : ρ (p (γ 0)) v = v := by simp [p, h0]
    change HasDerivAt (fun t => ℓ (c (γ t) • ρ (p (γ t)) v))
      (ℓ (π (pL (φ X)) v + ((φ X).factor / 2 * s) • v)) 0
    simp only [map_smul, smul_eq_mul, map_add]
    have h := hs.mul hp
    change HasDerivAt (fun t => c (γ t) * ℓ (ρ (p (γ t)) v))
      (((φ X).factor / 2 * s) * ℓ (ρ (p (γ 0)) v) + c (γ 0) * ℓ (π (pL (φ X)) v)) 0 at h
    rw [hc0, hp0, one_mul, add_comm] at h
    exact h
  · have hX : pL (φ ((P).ad k X)) = (Pc).ad (p k) (pL (φ X)) := by
      rw [D.complexLieChartEquiv_archimedeanAdjoint C]
      exact harrisUnitaryLieProjection_ad hn (κ k) (φ X)
    have hf : (φ ((P).ad k X)).factor = (φ X).factor := by
      rw [D.complexLieChartEquiv_archimedeanAdjoint C]
      exact harrisAd_factor (κ k).val (φ X)
    change c k • ρ (p k) (π (pL (φ X)) v + ((φ X).factor / 2 * s) • v) =
      π (pL (φ ((P).ad k X))) (c k • ρ (p k) v) +
        ((φ ((P).ad k X)).factor / 2 * s) • (c k • ρ (p k) v)
    rw [hX, hf, map_add, map_smul, smul_add, map_smul, hcov, smul_comm (c k)]

end Langlands.Shimura.KottwitzReal
