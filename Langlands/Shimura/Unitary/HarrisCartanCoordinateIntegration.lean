import Langlands.BaseChange.KappaLiftInversionMatching
import Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingReduction
import Langlands.Shimura.Unitary.HarrisAugmentedConjugationDifferential
import Batteries.Tactic.OpenPrivate

/-! # The Weyl image inequality for a Harris Cartan parametrization -/

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure NormedSpace Set
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.BaseChange Langlands.JacquetLanglands Langlands.LinearLieGroup
open private hasFDerivAt_cayleyInverse_one from Langlands.Shimura.Unitary.HarrisRealConjugationDifferential

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "S" => HarrisUnitaryLieModel (r + 1) I d
local notation "F" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S))
local notation "e" => harrisLieCoord (r + 1) I d
local notation "p" => harrisCayleyPoint (r + 1) I d
local notation "c" => harrisCayleyCoord (r + 1) I d
local notation "v" => harrisUnitaryMatrix (n := r + 1) (I := I) (d := d)
local notation "expG" => harrisUnitaryExp (r + 1) I d
local notation "P" => harrisCayleyTangentEquiv (r := r) (I := I) (d := d)

private theorem hasFDerivAt_expMatrix_linear (T : E →L[ℝ] S) :
    HasFDerivAt (fun δ => v (expG (T δ))) ((S).subtypeL.comp T) 0 := by
  let A := (S).subtypeL.comp T
  have h : HasFDerivAt exp (1 : M →L[ℝ] M) (A 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  exact (h.comp (0 : E) A.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

private theorem hasFDerivAt_cayleyCoord_exp_linear (T : E →L[ℝ] S) :
    HasFDerivAt (fun δ => c (expG (T δ))) ((P).symm.toLinearMap.toContinuousLinearMap.comp T) 0 := by
  let C := (e).toContinuousLinearMap.comp (subspaceProj S)
  let f := fun δ => v (expG (T δ))
  have h : HasFDerivAt cayleyInverse ((1 / 2 : ℝ) • (1 : M →L[ℝ] M)) (f 0) := by
    change HasFDerivAt cayleyInverse _ (v (expG (T 0)))
    rw [map_zero, harrisUnitaryExp_zero]
    exact hasFDerivAt_cayleyInverse_one
  refine (C.hasFDerivAt.comp (0 : E) (h.comp (0 : E) (hasFDerivAt_expMatrix_linear T))).congr_fderiv
    (ContinuousLinearMap.ext fun δ => ?_)
  change e (subspaceProj S (↑((1 / 2 : ℝ) • T δ) : M)) = (1 / 2 : ℝ) • e (T δ)
  rw [subspaceProj_coe, map_smul]

private theorem gauge_derivative_left_inverse (U T : E →L[ℝ] S) (ρ : G → E) (g : G)
    (B : F →L[ℝ] E) (hB : HasFDerivAt (fun x => ρ (g * p x)) B 0)
    (hconj : ∀ δ, g * expG (T δ) = expG (U δ) * g)
    (hρ : ∀ᶠ δ in 𝓝 (0 : E), ρ (expG (U δ) * g) = ρ g + δ) :
    ∀ δ, B ((P).symm (T δ)) = δ := by
  let f := fun δ => c (expG (T δ))
  have h0 : f 0 = 0 := by
    change c (expG (T 0)) = 0
    rw [map_zero, harrisUnitaryExp_zero, ← harrisCayleyPoint_zero,
      harrisCayleyCoord_point zero_mem_harrisCayleyDomain]
  have h := (show HasFDerivAt (fun x => ρ (g * p x)) B (f 0) by rw [h0]; exact hB).comp
    (0 : E) (hasFDerivAt_cayleyCoord_exp_linear T)
  have hInv : ∀ᶠ δ in 𝓝 (0 : E), IsUnit (v (expG (T δ)) + 1) := by
    have hc := (hasFDerivAt_expMatrix_linear T).continuousAt.add
      (show ContinuousAt (fun _ : E => (1 : M)) 0 from continuousAt_const)
    apply hc (Units.isOpen.mem_nhds ?_)
    change IsUnit (v (expG (T 0)) + 1)
    rw [map_zero, harrisUnitaryExp_zero]
    exact isUnit_one_add_one
  have heq : (fun δ => ρ g + δ) =ᶠ[𝓝 (0 : E)] (fun x => ρ (g * p x)) ∘ f := by
    filter_upwards [hρ, hInv] with δ hρδ hInvδ
    change ρ g + δ = ρ (g * p (c (expG (T δ))))
    rw [harrisCayleyPoint_coord hInvδ, hconj, hρδ]
  have h' := (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_add (ρ g)
  have he := (h.congr_of_eventuallyEq heq).unique h'
  exact fun δ => congrArg (fun A : E →L[ℝ] E => A δ) he

private theorem cartan_exp_conjugate (U : E →L[ℝ] S) (g t : G)
    (hcomm : ∀ δ, Commute (expG (U δ)) t) :
    let y := g⁻¹ * t * g
    let T := (harrisLieAdInv (r + 1) I d (g * y)).toContinuousLinearMap.comp U
    ∀ δ, g * expG (T δ) = expG (U δ) * g := by
  intro y T δ
  change g * expG (harrisLieAdInv (r + 1) I d (g * y) (U δ)) = _
  rw [harrisUnitaryExp_adInv]
  have h : g * y = t * g := by
    change g * (g⁻¹ * t * g) = t * g
    group
  rw [h]
  calc
    _ = t⁻¹ * (expG (U δ) * t) * g := by group
    _ = expG (U δ) * g := by rw [(hcomm δ).eq, inv_mul_cancel_left]

/-- The product of the absolute real-place Weyl discriminants. -/
def harrisUnitaryAbsoluteDiscriminant (t : G) : ℝ :=
  ∏ j, ‖weylDiscriminant (harrisUnitaryComponentUnit t j)‖

omit [Fintype I] in
theorem harrisUnitaryComponentUnit_inv (t : G) (j : I) :
    harrisUnitaryComponentUnit t⁻¹ j = (harrisUnitaryComponentUnit t j)⁻¹ := by
  exact (Units.map (Pi.evalMonoidHom (fun _ : I => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) j)).map_inv t.val

omit [Fintype I] in
theorem harrisUnitaryComponentUnit_mul (s t : G) (j : I) :
    harrisUnitaryComponentUnit (s * t) j = harrisUnitaryComponentUnit s j * harrisUnitaryComponentUnit t j :=
  (Units.map (Pi.evalMonoidHom (fun _ : I => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) j)).map_mul
    s.val t.val

theorem harrisUnitaryAbsoluteDiscriminant_inv_conj (g t : G) :
    harrisUnitaryAbsoluteDiscriminant (g⁻¹ * t * g)⁻¹ =
      harrisUnitaryAbsoluteDiscriminant t := by
  unfold harrisUnitaryAbsoluteDiscriminant
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [harrisUnitaryComponentUnit_inv, weylDiscriminant_inv_eq, harrisUnitaryComponentUnit_mul,
    harrisUnitaryComponentUnit_mul, harrisUnitaryComponentUnit_inv]
  simpa only [inv_inv] using congrArg norm
    (weylDiscriminant_conj (harrisUnitaryComponentUnit g j)⁻¹ (harrisUnitaryComponentUnit t j))

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]
  [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]

/-- The weighted Haar image inequality for an open family of regular Cartan
points and conjugators with equivariant coordinates for the left Cartan action. -/
def HarrisCartanCoordinateIntegrationStatement : Prop :=
  have := ‹BorelSpace (HarrisUnitaryGroup (r + 1) I d)›;
  have := ‹IsAddHaarMeasure (volume : Measure E)›;
  have := ‹BorelSpace E›;
  have := ‹FiniteDimensional ℝ E›;
  ∀ (μ : Measure G), μ.IsHaarMeasure →
    ∀ (τ : E → G) (U : E →L[ℝ] S) (ρ : G → E) (s : Set (G × E)),
      IsOpen s → ContinuousOn (harrisAugmentedConjugation τ ρ) s →
      (∀ a δ, τ (δ + a) = expG (U δ) * τ a) →
      (∀ a δ, Commute (expG (U δ)) (τ a)) →
      (∀ x ∈ s, ∀ j, IsRegularSemisimple (harrisUnitaryComponentUnit (τ x.2) j)) →
      (∀ x ∈ s,
        let y := x.1⁻¹ * τ x.2 * x.1
        let T := (harrisLieAdInv (r + 1) I d (x.1 * y)).toContinuousLinearMap.comp U
        let D := harrisUnitaryAdjointDefect y⁻¹
        ∃ j : E ≃ₗ[ℝ] D.ker, ∀ δ, T δ = (j δ : S)) →
      (∀ x ∈ s, ∃ B : F →L[ℝ] E, HasFDerivAt (fun u => ρ (x.1 * p u)) B 0 ∧
        ∀ᶠ δ in 𝓝 (0 : E), ρ (expG (U δ) * x.1) = ρ x.1 + δ) →
      ∀ f : G × E → ℝ≥0∞, Measurable f →
        (∫⁻ y in harrisAugmentedConjugation τ ρ '' s, f y ∂μ.prod volume) ≤
          ∫⁻ x in s, ENNReal.ofReal (harrisUnitaryAbsoluteDiscriminant (τ x.2)) *
            f (harrisAugmentedConjugation τ ρ x) ∂μ.prod volume

theorem harrisCartanCoordinateIntegration :
    HarrisCartanCoordinateIntegrationStatement (r := r) (I := I) (d := d) (E := E) := by
  intro μ hμ τ U ρ s hs hcont hτ hcomm hreg hker hρ f hf
  let A := harrisAugmentedConjugation τ ρ
  let J (x : G × E) := ENNReal.ofReal (harrisUnitaryAbsoluteDiscriminant (τ x.2))
  have hlocal (x : G × E) (hx : x ∈ s) :
      ∃ L : (F × E) →L[ℝ] F × E,
        HasFDerivAt (harrisCenteredCayleyMap A x) L (0, x.2) ∧ ENNReal.ofReal |L.det| ≤ J x := by
    obtain ⟨B, hB, hcov⟩ := hρ x hx
    let y := x.1⁻¹ * τ x.2 * x.1
    let T := (harrisLieAdInv (r + 1) I d (x.1 * y)).toContinuousLinearMap.comp U
    have hreg' (j : I) : IsRegularSemisimple (harrisUnitaryComponentUnit y⁻¹ j) := by
      change IsRegularSemisimple (harrisUnitaryComponentUnit (x.1⁻¹ * τ x.2 * x.1)⁻¹ j)
      rw [harrisUnitaryComponentUnit_inv, harrisUnitaryComponentUnit_mul, harrisUnitaryComponentUnit_mul,
        harrisUnitaryComponentUnit_inv]
      exact isRegularSemisimple_inv ((isRegularSemisimple_conj_iff _ _).mpr (hreg x hx j))
    have hconj : ∀ δ, x.1 * expG (T δ) = expG (U δ) * x.1 :=
      cartan_exp_conjugate U x.1 (τ x.2) (hcomm x.2)
    have hB' := gauge_derivative_left_inverse U T ρ x.1 B hB hconj hcov
    obtain ⟨L, hL, hdet⟩ := harrisAugmentedConjugationJacobian τ U ρ x.1 x.2 B
      (hτ x.2) hB hreg' (hker x hx) hB'
    refine ⟨L, hL, ?_⟩
    rw [hdet]
    change ENNReal.ofReal (harrisUnitaryAbsoluteDiscriminant (x.1⁻¹ * τ x.2 * x.1)⁻¹) ≤ J x
    rw [harrisUnitaryAbsoluteDiscriminant_inv_conj]
  classical
  let L (x : G × E) := if hx : x ∈ s then (hlocal x hx).choose else 0
  apply harrisCayleyGlobalImageBound μ hμ A s L J hs hcont _ f hf
  intro x hx
  rw [show L x = (hlocal x hx).choose from dite_eq_left hx]
  exact (hlocal x hx).choose_spec

end Langlands.Shimura
