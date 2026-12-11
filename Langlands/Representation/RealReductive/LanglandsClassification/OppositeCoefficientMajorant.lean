import Langlands.Representation.RealReductive.LanglandsClassification.MinimalSplitIwasawaWeight
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeDominantWeights

/-! # A single spherical weight for the rescaled coefficient -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}
  (h : P.IsMinimalRefinement S)

local notation "T" => zeroLeviRefinement h
local notation "dₘ" => minimalIwasawaCoordinates (zeroLeviRefinement h) (isMinimal_zeroLeviRefinement h)
local notation "Kₘ" => P.zeroLevi.maximalCompact
local notation "dk" => HarishChandraSchwartz.normalizedHaar Kₘ
local notation "A" => P.inductionSplitCoord
local notation "M" => P.inductionZeroLeviPart
local notation "N̄" => P.coverNbar (MonoidHom.id G)

local instance : MeasurableSpace Kₘ := borel Kₘ
local instance : BorelSpace Kₘ := ⟨rfl⟩
local instance : CompactSpace Kₘ := P.zeroLevi.compactSpace_maximalCompact

include h in
private theorem splitProjection_inductionSplitCoord_refinement (g : G) (k : Kₘ) :
    refinementSplitProjection P S (S.inductionSplitCoord (g * ((k : P.zeroLeviSubgroup) : G))) =
      A g := by
  rw [inductionSplitCoord_refinement h, map_add, refinementSplitProjection_inclusion h,
    refinementSplitProjection_levi h, add_zero]

private theorem rho_inductionSplitCoord_refinement (g : G) (k : Kₘ) :
    S.rho (S.inductionSplitCoord (g * ((k : P.zeroLeviSubgroup) : G))) =
      P.rho (A g) + (T).rho ((T).inductionSplitCoord (M g * k)) := by
  rw [rho_eq_refinementSplit_add_refinementLevi h, splitProjection_inductionSplitCoord_refinement h g k,
    inductionSplitCoord_refinement h, map_add, refinementLeviProjection_inclusion h,
    refinementLeviProjection_levi h, zero_add]

/-- Averaging the refined half-sum weight recovers the spherical factor in the zero Levi. -/
theorem integral_refined_splitWeight (g : G) :
    (∫ k : Kₘ, Real.exp (-S.rho (S.inductionSplitCoord (g * ((k : P.zeroLeviSubgroup) : G)))) ∂dk) =
      Real.exp (-P.rho (A g)) * RealReductiveGroup.sphericalXi dₘ (M g) := by
  rw [← mul_one (M g), ← inv_one, (T).sphericalXi_mul_inv_eq_integral_splitWeights
    (isMinimal_zeroLeviRefinement h), ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k => ?_
  dsimp only
  rw [rho_inductionSplitCoord_refinement h, one_mul, (T).inductionSplitCoord_compact k,
    map_zero, neg_zero, Real.exp_zero, mul_one, neg_add, Real.exp_add]

/-- The spherical majorant after extracting the gain from the open parameter. -/
def oppositeXiWeight (ε : ℝ) (n : N̄) : ℝ :=
  Real.exp (-(1 + ε) * P.rho (A n)) * RealReductiveGroup.sphericalXi dₘ (M n)

theorem oppositeXiWeight_eq_integral (ε : ℝ) (n : N̄) :
    oppositeXiWeight h ε n =
      Real.exp (-ε * P.rho (A n)) *
        (∫ k : Kₘ, Real.exp (-S.rho (S.inductionSplitCoord ((n : G) * ((k : P.zeroLeviSubgroup) : G))))
          ∂dk) := by
  rw [integral_refined_splitWeight h, ← mul_assoc, ← Real.exp_add]
  unfold oppositeXiWeight
  congr 2
  ring

theorem oppositeXiWeight_pos (ε : ℝ) (n : N̄) : 0 < oppositeXiWeight h ε n :=
  mul_pos (Real.exp_pos _) (RealReductiveGroup.sphericalXi_pos dₘ _)

theorem continuous_oppositeXiWeight (ε : ℝ) : Continuous (oppositeXiWeight h ε) := by
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let f (z : G) (k : Kₘ) := Real.exp (-S.rho
    (S.inductionSplitCoord (z * ((k : P.zeroLeviSubgroup) : G))))
  have hf : Continuous (Function.uncurry f) :=
    (S.rho.continuous_of_finiteDimensional.comp (S.continuous_inductionSplitCoord.comp
      (continuous_fst.mul (continuous_subtype_val.comp (continuous_subtype_val.comp
        continuous_snd))))).neg.rexp
  have hi : Continuous (fun z : G => ∫ k, f z k ∂dk) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := dk) hf isCompact_univ)
  have hg : Continuous (fun n : N̄ => Real.exp (-ε * P.rho (A n))) :=
    (continuous_const.mul (P.rho.continuous_of_finiteDimensional.comp
      (P.continuous_inductionSplitCoord.comp continuous_subtype_val))).rexp
  simpa only [funext (oppositeXiWeight_eq_integral h ε)] using
    (show Continuous (fun n : N̄ => Real.exp (-ε * P.rho (A n)) * ∫ k, f n k ∂dk) from
      hg.mul (hi.comp continuous_subtype_val))

variable (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- The two spherical factors in the mixed coefficient estimate give an integral over one
compact group. The ray estimate bounds its integrand by a single refined half-sum weight. -/
theorem exists_rescaledOppositeCoefficient_majorant (hR : R.IsInnerType)
    (hν : ν ∈ P.positiveConeTranslate 0) (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hu : σ.IsUnitary) (F₁ F₂ : P.normalizedInductionSmooth σ ν)
    (hF₁ : P.normalizedInductionEmbed σ ν F₁ ∈
      harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (hF₂ : P.normalizedInductionEmbed σ ν F₂ ∈
      harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) (m : P.zeroLeviSubgroup) :
    ∃ (ε C : ℝ), 0 < ε ∧ 0 ≤ C ∧ ∀ (H : P.splitPart), (∀ α ∈ P.positiveRoots, 0 < α H) →
      ∀ (t : ℝ), 0 ≤ t → ∀ n : N̄,
        ‖P.rescaledOppositeCoefficient σ ν F₁ F₂ m (t • H) n‖ ≤ C * oppositeXiWeight h ε n := by
  obtain ⟨C, hC, hcoeff⟩ := P.exists_rescaledOppositeCoefficientXiBound σ ν dₘ
    (P.isTemperedXi_of_temperedInducing σ hR hσ dₘ) hu F₁ F₂ hF₁ hF₂
  obtain ⟨ε, hε, hweights⟩ := exists_refined_oppositeWeight_bound h hR ν hν
  let reν : Module.Dual ℝ S.splitPart := Complex.reLm.comp
    ((ν : P.splitPart →ₗ[ℝ] ℂ).comp (refinementSplitProjection P S))
  obtain ⟨B, hB⟩ := S.exists_bound_inductionSplitCoord_left (reν + S.rho) (m : G)⁻¹
  refine ⟨ε, C * Real.exp B, hε, mul_nonneg hC (Real.exp_pos B).le, ?_⟩
  intro H hH t ht n
  let g : G := P.oppositeSplitConj (t • H) n
  let y : G := (m : G)⁻¹ * (n : G)
  let X (z : G) (k : Kₘ) := S.inductionSplitCoord (z * ((k : P.zeroLeviSubgroup) : G))
  have hproj (z : G) (k : Kₘ) : reν (X z k) = (ν (A z)).re :=
    congrArg (fun a => (ν a).re) (splitProjection_inductionSplitCoord_refinement h z k)
  let E (k : Kₘ) := (reν (X g k) - S.rho (X g k)) - (reν (X y k) + S.rho (X y k))
  let J (k : Kₘ) := B - S.rho (X n k) - ε * P.rho (A n)
  have hE (k : Kₘ) : E k ≤ J k := by
    have hb := hB ((n : G) * ((k : P.zeroLeviSubgroup) : G))
    rw [← mul_assoc] at hb
    change (reν (X n k) + S.rho (X n k)) - (reν (X y k) + S.rho (X y k)) ≤ B at hb
    have hw := hweights H hH n k t ht
    dsimp only at hw
    rw [splitProjection_inductionSplitCoord_refinement h (n : G) k] at hw
    change (reν (X g k) - S.rho (X g k)) - ((ν (A n)).re + S.rho (X n k)) ≤
      -S.rho (X n k) - ε * P.rho (A n) at hw
    rw [← hproj n k] at hw
    dsimp only [E, J]
    linarith
  have hX (z : G) : Continuous (X z) :=
    S.continuous_inductionSplitCoord.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val))
  have hr (z : G) := S.rho.continuous_of_finiteDimensional.comp (hX z)
  have hv (z : G) := reν.continuous_of_finiteDimensional.comp (hX z)
  have hcE : Continuous (fun k => Real.exp (E k)) :=
    ((hv g).sub (hr g) |>.sub ((hv y).add (hr y))).rexp
  have hcJ : Continuous (fun k => Real.exp (J k)) :=
    ((continuous_const.sub (hr n)).sub continuous_const).rexp
  have hi : (∫ k, Real.exp (E k) ∂dk) ≤ ∫ k, Real.exp (J k) ∂dk :=
    integral_mono (hcE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun k => Real.exp_le_exp.mpr (hE k))
  calc
    ‖P.rescaledOppositeCoefficient σ ν F₁ F₂ m (t • H) n‖ ≤
        Real.exp (((ν (A g)).re - P.rho (A g)) - ((ν (A y)).re + P.rho (A y))) *
          (C * RealReductiveGroup.sphericalXi dₘ (M g * (M y)⁻¹)) := hcoeff m (t • H) n
    _ = C * ∫ k, Real.exp (E k) ∂dk := by
      rw [(T).sphericalXi_mul_inv_eq_integral_splitWeights (isMinimal_zeroLeviRefinement h),
        mul_left_comm, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun k => ?_
      dsimp only
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [E, hproj]
      simp only [X, rho_inductionSplitCoord_refinement h]
      ring
    _ ≤ C * ∫ k, Real.exp (J k) ∂dk := mul_le_mul_of_nonneg_left hi hC
    _ = (C * Real.exp B) * oppositeXiWeight h ε n := by
      rw [oppositeXiWeight_eq_integral h, mul_assoc, ← mul_assoc (Real.exp B), ← Real.exp_add,
        ← integral_const_mul (Real.exp (B + -ε * P.rho (A n)))]
      congr 1
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun k => ?_
      dsimp only
      rw [← Real.exp_add]
      congr 1
      dsimp only [J, X]
      ring

end Langlands.RealReductive.ParabolicPair
