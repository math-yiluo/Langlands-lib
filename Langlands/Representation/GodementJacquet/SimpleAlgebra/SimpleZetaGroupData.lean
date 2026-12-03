import Langlands.Representation.GodementJacquet.SimpleAlgebra.SimpleZetaUnitHaar
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentZetaFourier
import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaExpansionAssembly
import Langlands.Representation.Conductor.EssentialScaledUniqueness

/-! # Zeta data in the unit group model -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory Filter Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.CentralSimple Langlands.RankinSelberg
open Langlands.Automorphic.DivisionHeckeClass

universe u

/-- Extend a function on units by zero to the whole algebra. -/
def extendUnitCoeff {B : Type*} [Ring B] (f : Bˣ → ℂ) (x : B) : ℂ := by
  classical
  exact if h : IsUnit x then f h.unit else 0

@[simp] theorem extendUnitCoeff_coe {B : Type*} [Ring B] (f : Bˣ → ℂ) (g : Bˣ) :
    extendUnitCoeff f (g : B) = f g := by
  classical
  rw [extendUnitCoeff, dite_eq_left g.isUnit]
  exact congrArg f (Units.ext g.isUnit.unit_spec)

@[simp] theorem extendUnitCoeff_of_not_isUnit {B : Type*} [Ring B] (f : Bˣ → ℂ)
    {x : B} (hx : ¬ IsUnit x) : extendUnitCoeff f x = 0 := by
  classical
  exact dite_eq_right hx

/-- A function vanishing off the units equals the canonical extension of its restriction. -/
theorem extendUnitCoeff_restrict {B : Type*} [Ring B] (f : B → ℂ)
    (hf : ∀ x, ¬ IsUnit x → f x = 0) : extendUnitCoeff (fun g : Bˣ => f g.val) = f := by
  funext x
  by_cases hx : IsUnit x
  · obtain ⟨g, rfl⟩ := hx
    exact extendUnitCoeff_coe _ _
  · rw [extendUnitCoeff_of_not_isUnit _ hx, hf _ hx]

@[simp] theorem extendUnitCoeff_inverse {B : Type*} [Ring B] [Nontrivial B] (f : Bˣ → ℂ) (x : B) :
    extendUnitCoeff f (Ring.inverse x) = extendUnitCoeff (fun g => f g⁻¹) x := by
  by_cases hx : IsUnit x
  · obtain ⟨g, rfl⟩ := hx
    simp only [Ring.inverse_unit, extendUnitCoeff_coe]
  · rw [Ring.inverse_non_unit _ hx, extendUnitCoeff_of_not_isUnit _ hx,
      extendUnitCoeff_of_not_isUnit _ (not_isUnit_zero)]

/-- Eventual truth on right half-planes, written as a filter so finite intersections
allow separate convergence bounds for every test. -/
abbrev zetaRightHalfPlane : Filter ℂ := comap Complex.re atTop

theorem eventually_zetaRightHalfPlane {P : ℂ → Prop} :
    (∀ᶠ s in zetaRightHalfPlane, P s) ↔ ∃ a : ℝ, ∀ s : ℂ, a < s.re → P s := by
  rw [eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun s hs => ha s.re hs.le s rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨a + 1, fun b hb s hs => ha s (by linarith)⟩

/-- Two functions agreeing on a right half-plane have the same rational continuation. -/
theorem rationalContinuation_of_eventuallyEq {q : ℕ} {f g : ℂ → ℂ} {E : RatFunc ℂ}
    (h : f =ᶠ[zetaRightHalfPlane] g) (hR : HasRationalContinuation q g E) :
    HasRationalContinuation q f E := by
  obtain ⟨a, ha⟩ := eventually_zetaRightHalfPlane.mp h
  exact Langlands.Conductor.HasRationalContinuation.congr_eventually hR a ha

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
variable [Algebra.IsCentral F B] [IsSimpleRing B] [TopologicalSpace B] [IsModuleTopology F B]
variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- The shifted zeta integrand with the coefficient expressed on the unit group. -/
def shiftedUnitZetaIntegrand (Φ : B → ℂ) (f : Bˣ → ℂ) (s : ℂ) (g : Bˣ) : ℂ :=
  Φ g.val * f g * (reducedNormAbs (F := F) g : ℂ) ^ (s + simpleZetaShift (reducedDegree F B))

/-- Absolute convergence and rational continuation for the shifted unit integral. -/
def HasShiftedUnitZetaValue (q : ℕ) (ν : Measure Bˣ) (Φ : B → ℂ) (f : Bˣ → ℂ) (R : RatFunc ℂ) : Prop :=
  (∀ᶠ s in zetaRightHalfPlane, Integrable (shiftedUnitZetaIntegrand F Φ f s) ν) ∧
  HasRationalContinuation q (fun s => ∫ g, shiftedUnitZetaIntegrand F Φ f s g ∂ν) R

omit [TopologicalSpace B] [IsModuleTopology F B] [BorelSpace B] [BorelSpace Bˣ] in
/-- The original zeta integral with a zero-extended coefficient has the same shifted
convergence and continuation data as its multiplicative version. -/
theorem hasShiftedUnitZetaValue_iff (q : ℕ) (μ : Measure B) (ν : Measure Bˣ)
    (hν : ∀ Φ f : B → ℂ, (∀ x, ¬ IsUnit x → f x = 0) → ∀ s : ℂ,
      (Integrable (simpleZetaIntegrand (residueNormalizedAbsoluteValue F) (reducedDegree F B) Φ f s) μ ↔
        Integrable (unitZetaIntegrand (F := F) Φ f s) ν) ∧
        simpleZetaIntegral (residueNormalizedAbsoluteValue F) (reducedDegree F B) μ Φ f s =
          ∫ g, unitZetaIntegrand (F := F) Φ f s g ∂ν)
    (Φ : B → ℂ) (f : Bˣ → ℂ) (R : RatFunc ℂ) :
    HasShiftedUnitZetaValue F q ν Φ f R ↔
      HasShiftedSimpleZetaValue q (residueNormalizedAbsoluteValue F) (reducedDegree F B) μ Φ
        (extendUnitCoeff f) R := by
  have h (s : ℂ) := hν Φ (extendUnitCoeff f) (fun _ hx => extendUnitCoeff_of_not_isUnit _ hx)
    (s + simpleZetaShift (reducedDegree F B))
  have he (s : ℂ) : unitZetaIntegrand (F := F) Φ (extendUnitCoeff f)
      (s + simpleZetaShift (reducedDegree F B)) = shiftedUnitZetaIntegrand F Φ f s := by
    funext g
    simp only [unitZetaIntegrand, shiftedUnitZetaIntegrand, extendUnitCoeff_coe]
  simp only [he] at h
  unfold HasShiftedUnitZetaValue HasShiftedSimpleZetaValue
  rw [eventually_zetaRightHalfPlane]
  have heq : (fun s => simpleZetaIntegral (residueNormalizedAbsoluteValue F) (reducedDegree F B)
      μ Φ (extendUnitCoeff f) (s + simpleZetaShift (reducedDegree F B))) =
        fun s => ∫ g, shiftedUnitZetaIntegrand F Φ f s g ∂ν := funext fun s => (h s).2
  rw [heq]
  constructor
  · rintro ⟨⟨a, ha⟩, hR⟩
    exact ⟨⟨a, fun s hs => (h s).1.mpr (ha s hs)⟩, hR⟩
  · rintro ⟨⟨a, ha⟩, hR⟩
    exact ⟨⟨a, fun s hs => (h s).1.mp (ha s hs)⟩, hR⟩

/-- Matched unit-group zeta data for a test and a coefficient. -/
def HasUnitZetaPair [CharZero F] (q : ℕ) (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure B)
    (ν : Measure Bˣ) (G : RatFunc ℂ) (Φ : SchwartzBruhat B) (f : Bˣ → ℂ) : Prop :=
  ∃ R D : RatFunc ℂ, HasShiftedUnitZetaValue F q ν Φ f R ∧
    HasShiftedUnitZetaValue F q ν (simpleFourierSB ψ μ Φ) (fun g => f g⁻¹) D ∧
    GammaFunctionalEquation q 1 0 G R D

omit [BorelSpace Bˣ] in
/-- A finite linear combination of group coefficients with the same gamma factor
preserves the matched zeta data. -/
theorem hasUnitZetaPair_sum [CharZero F] {q : ℕ} (hq : 1 < q) (ψ : UnitaryAdditiveCharacter F)
    (μ : AdditiveHaarMeasure B) (ν : Measure Bˣ) (G : RatFunc ℂ) (Φ : SchwartzBruhat B)
    {I : Type*} [Fintype I] (w : I → ℂ) (f : I → Bˣ → ℂ)
    (hf : ∀ i, HasUnitZetaPair F q ψ μ ν G Φ (f i)) :
    HasUnitZetaPair F q ψ μ ν G Φ (fun g => ∑ i, w i * f i g) := by
  classical
  choose R D hR hD hG using hf
  let Z (dual : Bool) (i : I) (s : ℂ) :=
    ∫ g, shiftedUnitZetaIntegrand F (if dual then (simpleFourierSB ψ μ Φ : B → ℂ) else Φ)
      (fun g => f i (if dual then g⁻¹ else g)) s g ∂ν
  have hsum (dual : Bool) :
      let Ψ := if dual then (simpleFourierSB ψ μ Φ : B → ℂ) else Φ
      ∀ᶠ s in zetaRightHalfPlane,
        Integrable (shiftedUnitZetaIntegrand F Ψ (fun g => ∑ i, w i * f i (if dual then g⁻¹ else g)) s) ν ∧
        (∫ g, shiftedUnitZetaIntegrand F Ψ (fun g => ∑ i, w i * f i (if dual then g⁻¹ else g)) s g ∂ν) =
         ∑ i, w i * Z dual i s := by
    let Ψ := if dual then (simpleFourierSB ψ μ Φ : B → ℂ) else Φ
    let H (i : I) (s : ℂ) := shiftedUnitZetaIntegrand F Ψ (fun g => f i (if dual then g⁻¹ else g)) s
    have hI (i : I) : ∀ᶠ s in zetaRightHalfPlane, Integrable (H i s) ν := by
      cases dual
      · exact (hR i).1
      · exact (hD i).1
    filter_upwards [eventually_all.mpr hI] with s hs
    have he : shiftedUnitZetaIntegrand F Ψ (fun g => ∑ i, w i * f i (if dual then g⁻¹ else g)) s =
        fun g => ∑ i, w i * H i s g := by
      funext g
      simp only [H, shiftedUnitZetaIntegrand, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hI' (i : I) : Integrable (fun g => w i * H i s g) ν := (hs i).const_mul _
    rw [he]
    refine ⟨integrable_finsetSum _ (fun i _ => hI' i), ?_⟩
    rw [integral_finsetSum _ (fun i _ => hI' i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hOne : HasRationalContinuation q (fun _ => 1) (1 : RatFunc ℂ) := by
    exact ⟨0, fun _ _ => by simp⟩
  have hTriv : GammaFunctionalEquation q 1 0 (1 : RatFunc ℂ) 1 1 := by
    simp [GammaFunctionalEquation]
  obtain ⟨hRsum, hDsum, hGsum⟩ := matchedZetaContinuations hq w 1 (Z false)
    (fun _ _ => 1) (Z true) (fun _ _ => 1) R (fun _ => 1) D (fun _ => 1) G 1
    (fun i => (hR i).2) (fun _ => hOne) (fun i => (hD i).2) (fun _ => hOne)
    hG (fun _ => hTriv)
  simp only [mul_one, map_one, one_mul] at hRsum hDsum hGsum
  exact ⟨_, _, ⟨(hsum false).mono (fun _ h => h.1),
    rationalContinuation_of_eventuallyEq ((hsum false).mono (fun _ h => h.2)) hRsum⟩,
    ⟨(hsum true).mono (fun _ h => h.1), rationalContinuation_of_eventuallyEq ((hsum true).mono (fun _ h => h.2)) hDsum⟩, hGsum⟩

end Langlands.GodementJacquet.SimpleAlgebra
