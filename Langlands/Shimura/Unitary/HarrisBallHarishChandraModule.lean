import Langlands.Shimura.Unitary.HarrisBallCompactFinite
import Langlands.Shimura.Unitary.HarrisBallLieAction
import Langlands.Representation.Archimedean.ContinuousFiniteVectorsGKModule

/-! # The Harish-Chandra module of the weighted polynomial action -/

noncomputable section

open MeasureTheory Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (W : BallSectionWeight r F) (τ : BallLeviAction r F) (hτ : τ.IsRegular)
variable (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))

local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "L" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "Ad" => HarrisUnitaryGroup.adjoint (r + 1) I d
local notation "L²" => Lp F 2 (ballMeasure r)
local notation "P" => ballPolynomialSpace W
local notation "E" => ballPolynomialDomain W
local notation "π" => ballUnitaryAction d τ
local notation "D" => ballPolynomialLieAction W τ hτ hW (d := d)

set_option maxHeartbeats 600000 in
/-- The infinitesimal action intertwines conjugation whenever the two vectors are polynomial. -/
theorem ballPolynomialLieAction_conj (g : G) (v w : E) (hw : π g (v : L²) = (w : L²))
    (Y : L) : π g (D Y v : L²) = (D (Ad g Y) w : L²) := by
  have alongCurve {γ : ℝ → G} {X : L} (hγ : IsHarrisUnitaryTangent γ X) :
      π g (D X v : L²) = (D (Ad g X) w : L²) := by
    have hv := hasDerivAt_ballUnitaryAction_polynomial W τ hτ hW hγ v
    have h₁ := ((π g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
    change HasDerivAt (fun t => π g (π (γ t) (v : L²))) (π g (D X v : L²)) 0 at h₁
    have h₂ := hasDerivAt_ballUnitaryAction_polynomial W τ hτ hW (hγ.conj g) w
    have he (t : ℝ) : π g (π (γ t) (v : L²)) = π (g * γ t * g⁻¹) (w : L²) := by
      rw [← hw, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
      rw [mul_assoc (g * γ t), inv_mul_cancel, mul_one]
    exact (h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (he t).symm)).unique h₂
  let R := harrisUnitaryLieRealForm (r + 1) I d
  have hreal (x : HarrisUnitaryLieModel (r + 1) I d) :
      π g (D (R.incl x) v : L²) = (D (Ad g (R.incl x)) w : L²) := by
    have hx : R.incl x ∈ harrisUnitaryRealForm (r + 1) I d := by
      change (x : M) + harrisArchimedeanInvolution (r + 1) I d (x : M) = 0
      rw [mem_harrisUnitaryLieModel_iff.mp x.property, add_neg_cancel]
    exact alongCurve (isHarrisUnitaryTangent_realCurve hx)
  rw [← R.incl_re_add_I_smul_incl_im Y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_smul, hreal]

variable [FiniteDimensional ℂ F] [Nontrivial F] (hirr : τ.IsIrreducibleOnStabilizer)

local notation "α" => ballUnitaryCompactAction W τ hτ hW (d := d)
local notation "V" => Subrepresentation.toSubmodule (continuousFinite α)
local notation "e" => ballUnitaryCompactFiniteEquiv W τ hτ hW (d := d) hirr

/-- The Lie action transported from weighted polynomials to the compact-finite vectors. -/
def ballUnitaryCompactFiniteLieAction : L →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (e).symm.lieConj.toLieHom.comp D

local notation "Dκ" => ballUnitaryCompactFiniteLieAction W τ hτ hW (d := d) hirr

theorem coe_coe_ballUnitaryCompactFiniteLieAction (Y : L) (v : V) :
    ((Dκ Y v : P) : L²) = (D Y (e v) : L²) :=
  congrArg Subtype.val ((e).apply_symm_apply (D Y (e v)))

/-- The transported Lie action is the norm derivative of the orbit map along any tangent curve. -/
theorem hasDerivAt_ballUnitaryPolynomialAction {γ : ℝ → G} {Y : L}
    (hγ : IsHarrisUnitaryTangent γ Y) (v : V) :
    HasDerivAt (fun t => ballUnitaryPolynomialAction W τ hτ hW (γ t) (v : P))
      (Dκ Y v : P) 0 := by
  have ha := hasDerivAt_ballUnitaryAction_polynomial W τ hτ hW hγ (e v)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_subtype_rng.mpr
  rw [coe_coe_ballUnitaryCompactFiniteLieAction]
  exact ha.tendsto_slope.congr fun t => rfl

set_option maxHeartbeats 600000 in
/-- The compact-finite vectors of the norm-one polynomial action form a Harish-Chandra module. -/
theorem isGKModule_ballUnitaryCompactFinite :
    (harrisUnitaryStabilizerPair (r + 1) I d).IsGKModule (continuousFinite α).toRepresentation Dκ := by
  apply HarishChandraPair.isGKModule_continuousFinite
  · intro x
    let f : K → G × P := fun k => ((k : G), x)
    have hincl : Continuous f :=
      continuous_subtype_val.prodMk continuous_const
    change Continuous (fun k : K => ballUnitaryPolynomialAction W τ hτ hW (k : G) x)
    exact (continuous_ballUnitaryPolynomialAction (d := d) W τ hτ hW).comp' (f := f) hincl
  · intro γ Y hγ v
    change IsHarrisUnitaryTangent (fun t => (γ t : G)) Y at hγ
    exact hasDerivAt_ballUnitaryPolynomialAction W τ hτ hW hirr
      (γ := fun t => (γ t : G)) hγ v
  · intro k Y v
    let w : V := (continuousFinite α).toRepresentation k v
    have hw : π (k : G) (e v : L²) = (e w : L²) := rfl
    apply Subtype.ext
    change π (k : G) ((Dκ Y v : P) : L²) = ((Dκ (Ad (k : G) Y) w : P) : L²)
    rw [coe_coe_ballUnitaryCompactFiniteLieAction, coe_coe_ballUnitaryCompactFiniteLieAction]
    exact ballPolynomialLieAction_conj W τ hτ hW (k : G) (e v) (e w) hw Y

end Langlands.Shimura
