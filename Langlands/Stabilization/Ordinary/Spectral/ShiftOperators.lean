import Langlands.Stabilization.Ordinary.Spectral.OrbitGrowth
import Langlands.Stabilization.Ordinary.Spectral.RecursiveBounds

/-! # Archimedean shift estimates and support across all radii -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 750000

open MeasureTheory
open scoped CompactlySupported Classical
open Langlands.Global Langlands.GroupScheme Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.TraceFormula.Ordinary.UnitaryModel

theorem norm_integrated_le_l1 {H : Type*} [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (U : UnitaryModel H) (m : Measure H) [IsFiniteMeasureOnCompacts m] (f : C_c(H, ℂ)) :
    ‖U.integrated m f‖ ≤ ∫ g, ‖f g‖ ∂m := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
  intro x
  rw [U.integrated_apply, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with g
  rw [norm_smul]
  exact congrArg (‖f g‖ * ·) (U.isometry g x.val)

theorem growth_of_integrated {H : Type*} [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (U : UnitaryModel H) (m : Measure H) [IsFiniteMeasureOnCompacts m] (f : C_c(H, ℂ))
    (hn : U.integrated m f ≠ 0) {b : ℂ} (hb : b ≠ 0) (a : ℕ → ℂ) (C R : ℝ)
    (h : ∀ n, ∃ g : C_c(H, ℂ), U.integrated m g = (b * a n) • U.integrated m f ∧
      (∫ y, ‖g y‖ ∂m) ≤ C * R ^ n) :
    ∃ K : ℝ, ∀ n, ‖a n‖ ≤ K * R ^ n := by
  obtain ⟨x, hx⟩ : ∃ x, U.integrated m f x ≠ 0 := by
    by_contra! hz
    exact hn (ContinuousLinearMap.ext hz)
  have hp := mul_pos (norm_pos_iff.mpr hb) ((norm_pos_iff (a := U.integrated m f x)).mpr hx)
  refine ⟨C * ‖x‖ / (‖b‖ * ‖U.integrated m f x‖), fun n => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  obtain ⟨g, he, hg⟩ := h n
  have hl := (U.integrated m g).le_of_opNorm_le ((U.norm_integrated_le_l1 m g).trans hg) x
  rw [he, smul_apply, norm_smul, norm_mul, mul_comm ‖b‖, mul_assoc,
    mul_right_comm C] at hl
  exact hl

end Langlands.TraceFormula.Ordinary.UnitaryModel

namespace Langlands.Stabilization.Ordinary.Spectral

open AdelicDiscrete DiscretePowers

universe w u z
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

namespace DiscretePowers.Representatives

variable {V W Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group W] [Fintype W] {ρ : W →* V ≃ₗᵢ[ℝ] V} (Z : Representatives ρ Ω)
  {D : DiscreteSystem.{w} G} (c : ∀ i, InfChar D i → Ω)

/-- Test the direction `v` by orbit shifts, allowing an additional smoothing
factor `b` that is nonzero at the label being tested. Only the exponential
rate of the integral bound must be independent of the representation. -/
def ShiftEstimate (x : Tests D) : Prop :=
  ∀ v : V, ∃ R : ℝ, 0 < R ∧ ∀ t (π : D.Support t),
    ∃ (b : Ω → ℂ) (P : ℕ → Operators D) (C : ℝ), b (label c π) ≠ 0 ∧ ∀ n,
      ScalarLaw (P n) t (fun σ => b (label c σ) * Z.orbitSum v n (label c σ)) ∧
      (∫ g, ‖(((P n).preserves π.1).normOneAction
        (sectionMap D π.1 (x π.1))).val g‖ ∂(D.component π.1).dg) ≤ C * R ^ n

variable {Z c} {x : Tests D}

set_option maxHeartbeats 2300000 in
theorem ShiftEstimate.orbitGrowth (h : Z.ShiftEstimate c x) :
    Z.OrbitGrowth {ω | ∃ (t : ℝ) (π : D.Support t), label c π = ω ∧
      character D (D.tag π) x ≠ 0} := by
  intro v
  obtain ⟨R, hR, hP⟩ := h v
  refine ⟨R, hR, ?_⟩
  rintro _ ⟨t, π, rfl, hπ⟩
  obtain ⟨b, P, C, hb, hs⟩ := hP t π
  let f := sectionMap D π.1 (x π.1)
  let m := (D.component π.1).dg
  let U := π.2.val.model
  have hn : U.integrated m f.val ≠ 0 := by
    intro he
    apply hπ
    change operatorTrace (U.integrated m f.val) = 0
    rw [he, operatorTrace_zero]
  refine U.growth_of_integrated m f.val hn hb (fun n => Z.orbitSum v n (label c π)) C R
    (fun n => ?_)
  obtain ⟨hsn, hbound⟩ := hs n
  refine ⟨(((P n).preserves π.1).normOneAction f).val, ?_, hbound⟩
  exact ((P n).preserves π.1).integrated_normOneAction
    (D.component π.1).data.induction.hG m U (hsn π) f

theorem ShiftEstimate.strip [CompleteSpace V] (h : Z.ShiftEstimate c x) :
    ∃ r : ℝ, ∀ t (π : D.Support t), character D (D.tag π) x ≠ 0 →
      ‖Complex.reCLM.comp (Z.z (label c π))‖ ≤ r := by
  obtain ⟨r, hr⟩ := h.orbitGrowth.strip
  exact ⟨r, fun t π hπ => hr _ ⟨t, π, rfl, hπ⟩⟩

end DiscretePowers.Representatives

namespace DiscreteInduction.Diagram.Parameters

variable {ι : Type u} {A : Diagram.{w,u} F ι} (P : Parameters.{w,u,z} A)

/-- The multiplier spaces and Weyl groups may vary with the site. -/
theorem supported_of_shifts
    {V W : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, CompleteSpace (V i)] [∀ i, Group (W i)] [∀ i, Fintype (W i)]
    {ρ : ∀ i, W i →* V i ≃ₗᵢ[ℝ] V i} (Z : ∀ i, Representatives (ρ i) (P.Ω i))
    (hpush : ∀ j c r, ∃ R, ∀ ν,
      ‖Complex.reCLM.comp ((Z (A.next j c)).z ν)‖ ≤ r →
      ‖Complex.reCLM.comp ((Z j).z (P.push j c ν))‖ ≤ R)
    (h : ∀ j x, (Z j).ShiftEstimate (P.coord j) x) (i : ι) (x : (A.site i).Test) :
    ∃ r : ℝ, 0 ≤ r ∧ P.Supported (fun j ω => ‖Complex.reCLM.comp ((Z j).z ω)‖) i r x :=
  P.supported_of_character _ hpush (fun j a => (h j a).strip) i x

end DiscreteInduction.Diagram.Parameters

end Langlands.Stabilization.Ordinary.Spectral
