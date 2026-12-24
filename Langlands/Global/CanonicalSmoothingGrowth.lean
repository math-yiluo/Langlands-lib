import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Global.AdelicRightConvolutionEnveloping
import Langlands.Automorphic.GroupSchemeAdelicUniformGrowth

/-! # Uniform moderate growth of canonical automorphic smoothings -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Pointwise CompactlySupported

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
open RepresentationGrowth InfiniteAdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {d N : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
local notation "H" => AdelicGroupPoints F G
local notation "μ" => canonicalMeasure F G
local notation "dg" => (Measure.haar : Measure H)
local notation "E" => Lp ℂ 2 μ

include hG in
/-- The exponent in the smoothing bound can be chosen before the kernel and vector. -/
theorem exists_uniform_canonicalL2Smoothing_bound (rho : MatrixRepresentation G (Fin N))
    (hN : 0 < N) (hrho : IsClosedSubgroup rho) :
    ∃ m : ℕ, ∀ k : C_c(H, ℂ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E) (x : H),
      ‖canonicalL2Smoothing k v x‖ ≤ C * adelicHeight F G rho x ^ m * ‖v‖ := by
  obtain ⟨m, hm⟩ := canonicalSubgroupConjugateGrowth hG rho hN hrho
  refine ⟨m, fun k => ?_⟩
  obtain ⟨w, _, hpair, hsq⟩ := exists_canonicalConvolutionKernel hG k
  obtain ⟨B, hB⟩ := k.hasCompactSupport.exists_bound_of_continuous k.continuous
  obtain ⟨C, hC, hmass⟩ := hm (tsupport k * (tsupport k)⁻¹)
    (k.hasCompactSupport.mul k.hasCompactSupport.inv)
  let L := B * ∫ a, ‖k a‖ ∂dg
  have hL : 0 ≤ L := mul_nonneg ((norm_nonneg _).trans (hB 1)) (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨Real.sqrt (L * C), Real.sqrt_nonneg _, fun v x => ?_⟩
  rw [show canonicalL2Smoothing k v x = inner ℂ (w x) v from (hpair x v).2.symm]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hx := one_le_pow₀ (one_le_adelicHeight F G rho hN x) (n := m)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hx))).mp ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hL hC), mul_assoc]
  refine (hsq x B hB).trans (mul_le_mul_of_nonneg_left ((hmass x).trans ?_) hL)
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide)) hC

/-- The finite-level smooth rational function represented by a canonical smoothing. -/
def canonicalSmoothRational {k : H → ℂ} (hk : IsAdelicTestFunction F G k) (v : E) :
    FinitePlotSmoothRationalFunctions F G := by
  have h := isAdelicSmoothFunction_canonicalL2Smoothing hG hs hk v
  have hi := principal_le_rationalSubgroup F G (canonicalRestrictionTorus F G)
    (canonicalRestrictionComponent F G)
  let f : ContinuousRationalFunctions F G :=
    ⟨⟨canonicalL2Smoothing k v, fun r => canonicalL2Smoothing_mul k v _ (hi ⟨r, rfl⟩)⟩, h.1⟩
  refine ⟨f, (mem_infinitePlotSmoothSubrepresentation F G f).mpr h.2.1,
    ⟨⟨h.2.2.choose, h.2.2.choose_spec.1⟩, ?_⟩⟩
  intro u
  exact Subtype.ext (Subtype.ext (funext (h.2.2.choose_spec.2 u u.property)))

@[simp] theorem evaluate_canonicalSmoothRational {k : H → ℂ} (hk : IsAdelicTestFunction F G k)
    (v : E) : evaluate F G (canonicalSmoothRational hG hs hk v).val = canonicalL2Smoothing k v := rfl

variable (hcalc : AdelicDifferentialCommutator F G hs)

/-- An enveloping derivative is smoothing by another test, independent of the input vector. -/
theorem canonicalSmoothRational_derivative {k : H → ℂ} (hk : IsAdelicTestFunction F G k)
    (a : AdelicEnvelopingAlgebra F G hs) :
    ∃ l : H → ℂ, IsAdelicTestFunction F G l ∧ tsupport l ⊆ tsupport k ∧ ∀ v : E,
      evaluate F G (adelicEnvelopingAction F G hs hcalc a (canonicalSmoothRational hG hs hk v)).val =
        canonicalL2Smoothing l v := by
  obtain ⟨l, hl, hsub, hlk⟩ := adelicRightConvolutionEnveloping hs hcalc a k hk
  refine ⟨l, hl, hsub, fun v => ?_⟩
  funext x
  let f := canonicalSmoothRational hG hs hk v
  let : AddCommGroup (FinitePlotSmoothRationalFunctions F G) := Module.addCommMonoidToAddCommGroup ℂ
  have he := finitePlotSmoothSlice_envelopingAction F G hs hcalc a (finite F G x) f
  have hd := he.trans (hlk (canonicalL2Pullback v) (measurable_canonicalL2Pullback v)
    (locallyIntegrable_canonicalL2Pullback hG v) (finite F G x))
  have hv := congrArg (fun s : InfinitePlotSmoothFunctions F G => s.val (infinite F G x)) hd
  change evaluate F G (adelicEnvelopingAction F G hs hcalc a f).val
    (pair F G (infinite F G x) (finite F G x)) = canonicalL2Smoothing l v
    (pair F G (infinite F G x) (finite F G x)) at hv
  rw [pair_projections] at hv
  exact hv

/-- All enveloping derivatives have the same growth exponent. -/
theorem canonicalSmoothRational_uniformGrowth (rho : MatrixRepresentation G (Fin N))
    (hN : 0 < N) (hrho : IsClosedSubgroup rho) {k : H → ℂ} (hk : IsAdelicTestFunction F G k)
    (v : E) : HasAdelicUniformModerateGrowth F G rho hs hcalc
      (canonicalSmoothRational hG hs hk v) := by
  obtain ⟨m, hm⟩ := exists_uniform_canonicalL2Smoothing_bound hG rho hN hrho
  apply (hasAdelicUniformModerateGrowth_iff F G rho hs hcalc hN _).mpr
  refine ⟨m, fun a => ?_⟩
  obtain ⟨l, hl, _, he⟩ := canonicalSmoothRational_derivative hG hs hcalc hk a
  let u : C_c(H, ℂ) := ⟨⟨l, hl.1.1⟩, hl.2.1⟩
  obtain ⟨C, hC, hb⟩ := hm u
  refine ⟨C * ‖v‖, mul_nonneg hC (norm_nonneg _), fun x => ?_⟩
  rw [he, mul_right_comm]
  exact hb v x

end Langlands.Global.RestrictionSplitCentre
