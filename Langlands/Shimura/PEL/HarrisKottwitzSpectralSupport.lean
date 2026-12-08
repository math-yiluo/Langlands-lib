import Langlands.Shimura.PEL.HarrisKottwitzAdelicTest
import Langlands.TraceFormula.CanonicalTwistedIsotypicTrace

/-! # Central support of the Harris spectral trace -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal Langlands.Analysis Langlands.Global Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "G" => D.rationalGroupScheme
local notation "σ" => D.rationalInvolution
local notation "Apts" => AdelicGroupPoints ℚ G
local notation "H" => Lp ℂ 2 (canonicalMeasure ℚ G)

private theorem mem_center_adelicPoint
    (z : ↥(Subgroup.center (D.rationalInvolution.Points ℝ) ⊓ normOne D.rationalInvolution)) :
    D.adelicPointsContinuousEquiv.symm (z.val, 1) ∈ Subgroup.center Apts := by
  let e := D.adelicPointsContinuousEquiv
  rw [Subgroup.mem_center_iff]
  intro y
  apply e.injective
  change e (y * e.symm (z.val, 1)) = e (e.symm (z.val, 1) * y)
  simp only [_root_.map_mul, e.apply_symm_apply, Prod.mul_def, mul_one, one_mul]
  exact Prod.ext (Subgroup.mem_center_iff.mp z.property.1 (e y).1) rfl

variable (hG : IsConnectedReductive D.rationalGroupScheme)

local notation "R" => canonicalL2BoundedRightAction hG

private theorem canonicalIntegratedAction_leftCovariant (ψ : Apts → ℂ)
    (hψ : Integrable ψ (Measure.haar : Measure Apts)) (a : Apts) (c : ℂˣ)
    (hc : ∀ g, ψ (a * g) = (c : ℂ) * ψ g) (x : H) :
    R a (canonicalIntegratedAction ℚ G hG ψ hψ x) =
      (c⁻¹ : ℂˣ) • canonicalIntegratedAction ℚ G hG ψ hψ x := by
  have hI : Integrable (fun g => ψ g • R g x) (Measure.haar : Measure Apts) :=
    isometricActionIntegrand_integrable _ R (norm_canonicalL2RightAction hG)
      (fun y => (continuous_canonicalL2RightAction_orbit hG y).aestronglyMeasurable) ψ hψ x
  rw [L2Factorization.canonicalIntegratedAction_apply, ← (R a).integral_comp_comm hI]
  have hcov (g : Apts) : R a (ψ g • R g x) =
      (c⁻¹ : ℂˣ) • (ψ (a * g) • R (a * g) x) := by
    change R a (ψ g • R g x) = (((c⁻¹ : ℂˣ) : ℂ)) • (ψ (a * g) • R (a * g) x)
    rw [map_smul, hc, smul_smul, ← mul_assoc, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ (Units.ne_zero c), one_mul, _root_.map_mul]
    rfl
  simp_rw [hcov]
  change (∫ g, (((c⁻¹ : ℂˣ) : ℂ)) • (ψ (a * g) • R (a * g) x) ∂Measure.haar) =
    (((c⁻¹ : ℂˣ) : ℂ)) • (∫ g, ψ g • R g x ∂Measure.haar)
  rw [integral_smul, integral_mul_left_eq_self (fun g => ψ g • R g x) a]

/-- Every irreducible canonical summand on which a centre-covariant adelic test acts
nontrivially has the inverse central character on the norm-one real centre. -/
theorem canonicalSummand_inverseCentralCharacter
    (ψ : Apts → ℂ) (hψ : Integrable ψ (Measure.haar : Measure Apts))
    (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
    (hψc : ∀ (z : ↥(Subgroup.center (D.rationalInvolution.Points ℝ) ⊓ normOne D.rationalInvolution))
      (g : Apts), ψ (D.adelicPointsContinuousEquiv.symm (z.val, 1) * g) =
      (χ (centreNormOneToCentre D z) : ℂ) * ψ g)
    (V : Submodule ℂ H)
    (hV : IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ G centralSplitTorusCharacter hG) V)
    (hNZ : ∃ x ∈ V, canonicalIntegratedAction ℚ G hG ψ hψ x ≠ 0) :
    ∀ (z : ↥(Subgroup.center (D.rationalInvolution.Points ℝ) ⊓ normOne D.rationalInvolution))
      (x : H), x ∈ V →
      R (D.adelicPointsContinuousEquiv.symm (z.val, 1)) x =
        ((χ (centreNormOneToCentre D z))⁻¹ : ℂˣ) • x := by
  intro z x hx
  let a := D.adelicPointsContinuousEquiv.symm (z.val, 1)
  let c : ℂ := (((χ (centreNormOneToCentre D z))⁻¹ : ℂˣ) : ℂ)
  let B := R a - c • ContinuousLinearMap.id ℂ H
  let W := V ⊓ LinearMap.ker B.toLinearMap
  have hWa (v : H) : v ∈ W ↔ v ∈ V ∧ R a v = c • v := by
    change (v ∈ V ∧ B v = 0) ↔ _
    simp only [B, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, sub_eq_zero]
  have hWc : IsClosed (W : Set H) := hV.1.inter B.isClosed_ker
  have hVi : ∀ g, ∀ v ∈ V, R g v ∈ V := hV.2.2.1
  have hWi : ∀ g, ∀ v ∈ W, R g v ∈ W := by
    intro g v hv
    obtain ⟨hvV, hva⟩ := (hWa v).mp hv
    refine (hWa _).mpr ⟨hVi g v hvV, ?_⟩
    have hComm : Commute a g :=
      (Subgroup.mem_center_iff.mp (D.mem_center_adelicPoint z) g).symm
    have hcomm : R a (R g v) = R g (R a v) :=
      congrArg (fun T : H →L[ℂ] H => T v) (hComm.map R).eq
    rw [hcomm, hva, map_smul]
  have hWnz : W ≠ ⊥ := by
    obtain ⟨v, hv, hnz⟩ := hNZ
    let w := canonicalIntegratedAction ℚ G hG ψ hψ v
    have hw : w ∈ W := (hWa w).mpr
      ⟨canonicalIntegratedAction_mem_of_invariant ℚ G hG hV.1 hVi ψ hψ hv,
        D.canonicalIntegratedAction_leftCovariant hG ψ hψ a (χ (centreNormOneToCentre D z))
          (hψc z) v⟩
    intro he
    have hw' : w ∈ (⊥ : Submodule ℂ H) := he ▸ hw
    exact hnz (by simpa using hw')
  have hWV : W = V := (hV.2.2.2 W inf_le_left hWc hWi).resolve_left hWnz
  exact ((hWa x).mp (hWV.symm ▸ hx)).2

end Langlands.Shimura.CentralSimpleUnitaryData
