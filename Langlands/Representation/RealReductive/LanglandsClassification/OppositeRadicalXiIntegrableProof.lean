import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalXiIntegrableStatement
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeXiIntegrability
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeKeyLemma
import Langlands.Representation.RealReductive.SphericalXiCoordinates
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Integrability of the open-chamber Harish-Chandra weight on the opposite radical -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Filter MeasureTheory Langlands.LinearLieGroup

open private traceForm_refinement_projection traceDual_rho_in_chamber exists_small_dominant_shift
  antitone_traceForm_opposite_mul_compact tendsto_traceForm_opposite_mul_compact from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeDominantWeights
open private splitProjection_inductionSplitCoord_refinement from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeCoefficientMajorant

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace ParabolicPair

variable {P S : ParabolicPair R}

/-- Along the opposite radical the open parameter dominates a positive multiple of the
half sum of restricted roots. -/
private theorem exists_le_oppositeSplitWeight (h : P.IsMinimalRefinement S) (hR : R.IsInnerType)
    (η : Module.Dual ℝ P.splitPart)
    (hη : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < η H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : P.coverNbar (MonoidHom.id G),
      ε * P.rho (P.inductionSplitCoord (n : G)) ≤ η (P.inductionSplitCoord (n : G)) := by
  obtain ⟨N, hN⟩ := P.exists_isTraceDual_of_linearForm η
  have hNpos (α : Module.Dual ℝ P.splitPart) (hα : α ∈ P.positiveRoots) : 0 < α N := by
    obtain ⟨H, hH⟩ := P.exists_isTraceDual_of_linearForm α
    have hpos := hη α hα H hH
    rwa [← hN H, traceForm_comm (N : 𝔸) (H : 𝔸), hH N] at hpos
  obtain ⟨C, hC⟩ := P.exists_isTraceDual_of_linearForm P.rho
  obtain ⟨D, hD⟩ := S.exists_isTraceDual_of_linearForm S.rho
  obtain ⟨ε, hε, hweights⟩ :=
    exists_small_dominant_shift h hNpos (traceDual_rho_in_chamber h.1 hD)
  let V := Submodule.inclusion h.2.1 N - ε • Submodule.inclusion h.2.1 C
  have hV (X : S.splitPart) : traceForm (V : 𝔸) X =
      η (refinementSplitProjection P S X) - ε * P.rho (refinementSplitProjection P S X) := by
    change traceForm ((N : 𝔸) - ε • (C : 𝔸)) X = _
    rw [traceForm_sub_left, traceForm_smul_left, traceForm_refinement_projection N X,
      traceForm_refinement_projection C X, hN, hC]
  refine ⟨ε, hε, fun n => ?_⟩
  let k : P.zeroLevi.maximalCompact := 1
  have hmono := antitone_traceForm_opposite_mul_compact h hR P.regularElement
    (fun _ hα => hα.2) V (fun α hα => (hweights α hα).2) n k
  have hlim := tendsto_traceForm_opposite_mul_compact P.regularElement
    (fun _ hα => hα.2) V n k
  have hnonneg := le_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => hmono ht)
  have hzero : (P.oppositeSplitConj ((0 : ℝ) • P.regularElement) n : G) = n := by
    rw [zero_smul, P.coe_oppositeSplitConj, P.splitPartExp_zero, Subgroup.coe_one, one_mul,
      inv_one, mul_one]
  have hproj := splitProjection_inductionSplitCoord_refinement h (n : G) k
  dsimp only at hnonneg
  rw [hzero, hV, hproj] at hnonneg
  exact sub_nonneg.mp hnonneg

end ParabolicPair

/-- In the open chamber the Harish-Chandra weight is integrable for every Haar measure on
the opposite radical. -/
theorem oppositeRadicalXiIntegrable (R : RealReductiveGroup 𝔸 G) :
    OppositeRadicalXiIntegrableStatement R := by
  intro hR P d η hη N μ hμ
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let : MeasurableSpace (G ⧸ P.inducingSubgroup) := borel _
  let : BorelSpace (G ⧸ P.inducingSubgroup) := ⟨rfl⟩
  let : μ.IsHaarMeasure := hμ
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : T2Space G := R.t2Space
  let : SecondCountableTopology G := R.secondCountableTopology
  let : LocallyCompactSpace N := (TemperedOpposite.isClosed_coverNbar P).locallyCompactSpace
  let : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  let : P.oppositeHaar.IsHaarMeasure := P.isHaarMeasure_oppositeHaar hR
  obtain ⟨S, h⟩ := exists_minimal_refinement P
  obtain ⟨ε, hε, hle⟩ := ParabolicPair.exists_le_oppositeSplitWeight h hR η hη
  have hint : Integrable (ParabolicPair.oppositeXiWeight h ε) μ := by
    rw [Measure.isMulLeftInvariant_eq_smul μ P.oppositeHaar]
    exact (ParabolicPair.integrable_oppositeXiWeight h hR hε).smul_measure_nnreal
  let weight (n : N) := Real.exp (-((η + P.rho) (P.inductionSplitCoord (n : G)))) *
    RealReductiveGroup.sphericalXi d (P.inductionZeroLeviPart (n : G))
  let correction (n : N) :=
    Real.exp (ε * P.rho (P.inductionSplitCoord (n : G)) - η (P.inductionSplitCoord (n : G)))
  have hweight : weight = fun n => correction n * ParabolicPair.oppositeXiWeight h ε n := by
    funext n
    unfold weight correction ParabolicPair.oppositeXiWeight
    rw [RealReductiveGroup.sphericalXi_eq_of_iwasawaCoordinates d
      ((ParabolicPair.zeroLeviRefinement h).minimalIwasawaCoordinates
        (ParabolicPair.isMinimal_zeroLeviRefinement h)), ← mul_assoc, ← Real.exp_add]
    congr 2
    simp only [LinearMap.add_apply]
    ring
  have hcont : Continuous correction := by
    have hsplit := P.continuous_inductionSplitCoord.comp
      (continuous_subtype_val : Continuous ((↑) : N → G))
    exact ((continuous_const.mul (P.rho.continuous_of_finiteDimensional.comp hsplit)).sub
      (η.continuous_of_finiteDimensional.comp hsplit)).rexp
  change Integrable weight μ
  rw [hweight]
  refine hint.mono' (hcont.mul (ParabolicPair.continuous_oppositeXiWeight h ε)).aestronglyMeasurable
    (Eventually.of_forall fun n => ?_)
  have hpos := (ParabolicPair.oppositeXiWeight_pos h ε n).le
  have hc : correction n ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hle n))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hpos)]
  exact mul_le_of_le_one_left hpos hc

end Langlands.RealReductive
