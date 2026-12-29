import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallGraphLift
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMoments
import Langlands.Analysis.NormalizedAverageApproximation

/-! # Compact moments through a closed graph -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.PrincipalGraph

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis _root_.MeasureTheory
open Langlands.RealReductive.HilbertSmooth Langlands.RealReductive.CompactCompression
open private weak_average underlying_average from Langlands.Endoscopy.GenericIntertwining.ArchimedeanMoments

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {π : HilbertRepresentation.{v,b} G} {τ : HilbertRepresentation.{v,d} G}
  (a : PrincipalGraph R π τ)
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ρ : Measure K) [ρ.IsHaarMeasure] [IsProbabilityMeasure ρ]

omit [ρ.IsHaarMeasure] in
theorem average_mem (t : C(K, ℂ)) {x y} (h : (x,y) ∈ a.space) :
    (average K ρ π t x, average K ρ τ t y) ∈ a.space := by
  have hi : Integrable (fun k : K => t k • π.action k.val x) ρ :=
    (t.continuous.smul (π.continuous_action.comp
      (continuous_subtype_val.prodMk continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun k : K => t k • τ.action k.val y) ρ :=
    (t.continuous.smul (τ.continuous_action.comp
      (continuous_subtype_val.prodMk continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (∫ k : K, (t k • π.action k.val x, t k • τ.action k.val y) ∂ρ) =
      (average K ρ π t x, average K ρ τ t y) := by
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℂ π.Space τ.Space).integral_comp_comm (hi.prodMk hj)).symm
    · exact ((ContinuousLinearMap.snd ℂ π.Space τ.Space).integral_comp_comm (hi.prodMk hj)).symm
  rw [← he]
  exact NormalizedAverage.integral_mem_of_isClosed a.space a.closed (hi.prodMk hj)
    (fun k => a.space.smul_mem (t k) (a.stable k.val _ _ h))

/-- A compact moment of a smooth functional on the second coordinate is bounded in
just the first Hilbert coordinate when the first representation is admissible. -/
theorem bounded (hadm : Langlands.Archimedean.IsAdmissible π.action K)
    (t : C(K, ℂ)) (ht : IsLeftFinite t) (D : HilbertSmooth R τ →L[ℂ] ℂ) :
    ∃ L : π.Space →L[ℂ] ℂ, ∀ x (y : HilbertSmooth R τ), (x, derivative R τ [] y) ∈ a.space →
      (∫ k : K, t k * D (action R τ k.val y) ∂ρ) = L x := by
  let T := average K ρ π t
  let : FiniteDimensional ℂ T.range := finite_average K ρ π hadm ht
  obtain ⟨d, hd⟩ := LinearMap.exists_extend (D.toLinearMap.comp (toSmooth R τ).symm.toLinearMap)
  let E := ((d.comp a.extension).comp T.range.subtype).toContinuousLinearMap
  refine ⟨E.comp T.rangeRestrict, fun x y h => ?_⟩
  obtain ⟨z, hz⟩ := weak_average R τ ρ t y
  have he : d (derivative R τ [] z) = D z := LinearMap.congr_fun hd (toSmooth R τ z)
  change _ = d (a.extension (average K ρ π t x))
  rw [a.extension_eq (a.average_mem ρ t h), ← underlying_average R τ ρ t y z hz, he, hz.apply D]
  simp only [map_smul, smul_eq_mul]

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {A : ParabolicPair P.zeroLevi} {δ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup}
  {α : A.ComplexDual} (c : PrincipalGraph P.zeroLevi σ (A.normalizedInduction δ α))
  (hadm : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
  (t : C(P.zeroLevi.maximalCompact, ℂ)) (ht : IsLeftFinite t) (d : δ.Space →L[ℂ] ℂ)

/-- The moment taken after evaluation at the identity in the smaller principal series. -/
def moment : σ.Space →L[ℂ] ℂ :=
  (c.bounded P.zeroLevi.maximalCompactHaar hadm t ht (d.comp (A.smoothHilbertEvaluation δ α))).choose

set_option maxHeartbeats 800000 in
theorem moment_apply (hδ : δ.IsUnitary) {x : P.ComplexDual} {F : P.normalizedInductionSmooth σ x}
    {H : (P.refinement A).normalizedInductionSmooth (P.refinementCoefficient A δ)
      (P.parabolicRefinementParameter A α x)} (h : c.Relates F H) (g : G) :
    (∫ k : P.zeroLevi.maximalCompact, t k * d (H.val (g * (k.val⁻¹ : G)))
      ∂P.zeroLevi.maximalCompactHaar) = c.moment hadm t ht d (F.val g) := by
  let f := ParabolicPair.levelSection δ α x g H
  let y := A.smoothInductionToHilbert δ α hδ f
  have he : A.smoothInductionReconstruct δ α y = f :=
    A.injective_normalizedInductionEmbed δ α (A.embed_smoothInductionReconstruct δ α y)
  refine Eq.trans ?_ ((c.bounded P.zeroLevi.maximalCompactHaar hadm t ht
    (d.comp (A.smoothHilbertEvaluation δ α))).choose_spec (F.val g) y (h g))
  apply integral_congr_ae
  filter_upwards with k
  have hk := A.smoothInductionReconstruct_apply δ α y k.val⁻¹
  rw [he, inv_inv] at hk
  exact congrArg (fun w => t k * d w) hk

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.PrincipalGraph
