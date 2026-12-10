import Langlands.Covering.KazhdanPatterson.KPArchimedeanChartIntegration

/-! # Finite products of weighted rank-one charts -/

noncomputable section

open Function MeasureTheory NumberField Set
open Langlands.Global
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped BigOperators Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson

variable {K : Type*} [Field K]
  {I J : Type*} [Fintype I] [Fintype J]

local notation "Places" => ArchimedeanPlaceIndex K
local notation "Scalars" => archimedeanPlaceScalar K
local notation "W" => ℝ × ℝ

/-- Take one Lebesgue integral for each member of a finite family of real and
complex rank-one charts. The same place may occur several times. -/
def kpWeightedChartIntegral (v : I → Places) (u : I → ℂ) (F : (I → W) → ℂ) : ℂ :=
  ∫ x : (∀ i, Scalars (v i)), (∏ i, kpRankOneChartWeight (v i) (u i) (x i)) *
    F (fun i => kpRankOneChartCoordinate (v i) (x i)) ∂Measure.pi (fun _ => volume)

theorem integrable_kpRankOneChartWeight (v : Places) {u : ℂ} (hu : 0 < u.re) :
    Integrable (kpRankOneChartWeight v u) volume := by
  cases v with
  | inl v => exact integrable_cotangentMellinWeight hu
  | inr v => exact integrable_polarMellinWeight hu

theorem integrable_kpWeightedChartIntegral (v : I → Places) (u : I → ℂ)
    (hu : ∀ i, 0 < (u i).re) {F : (I → W) → ℂ} (hF : Continuous F) :
    Integrable (fun x : (∀ i, Scalars (v i)) =>
      (∏ i, kpRankOneChartWeight (v i) (u i) (x i)) *
        F (fun i => kpRankOneChartCoordinate (v i) (x i))) (Measure.pi fun _ => volume) := by
  have hp : Measurable (fun x : (∀ i, Scalars (v i)) =>
      fun i => kpRankOneChartCoordinate (v i) (x i)) :=
    Measurable.of_eval (fun i => (measurable_kpRankOneChartCoordinate (v i)).comp
      (measurable_pi_apply i))
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_univ_pi fun _ : I => isCompact_kpRankOneChartRectangle) hF.continuousOn
  exact (Integrable.fintype_prod_dep fun i => integrable_kpRankOneChartWeight (v i) (hu i)).smul_bdd B
    (hF.comp_stronglyMeasurable hp.stronglyMeasurable).aestronglyMeasurable
    (ae_of_all _ fun x => hB _ (fun i _ => kpRankOneChartCoordinate_mem_rectangle (v i) (x i)))

theorem kpWeightedChartIntegral_of_isEmpty [IsEmpty I] (v : I → Places) (u : I → ℂ)
    (F : (I → W) → ℂ) (y : I → W) :
    kpWeightedChartIntegral v u F = F y := by
  have h (x : ∀ i, Scalars (v i)) : (fun i => kpRankOneChartCoordinate (v i) (x i)) = y :=
    Subsingleton.elim _ _
  simp [kpWeightedChartIntegral, h, measureReal_def]

/-- Regroup the factors of a weighted product integral along a disjoint
union, integrating the left block first. -/
theorem kpWeightedChartIntegral_sum (v : I → Places) (w : J → Places)
    (u : I → ℂ) (s : J → ℂ) (hu : ∀ i, 0 < (u i).re) (hs : ∀ j, 0 < (s j).re)
    {F : (I ⊕ J → W) → ℂ} (hF : Continuous F) :
    kpWeightedChartIntegral (Sum.elim v w) (Sum.elim u s) F =
      kpWeightedChartIntegral w s (fun b => kpWeightedChartIntegral v u (fun a => F (Sum.elim a b))) := by
  let X (i : I ⊕ J) := Scalars (Sum.elim v w i)
  let μ (i : I ⊕ J) : Measure (X i) := volume
  let e := (MeasurableEquiv.sumPiEquivProdPi X).symm
  have he := measurePreserving_sumPiEquivProdPi_symm μ
  let G (x : ∀ i, X i) :=
    (∏ i, kpRankOneChartWeight (Sum.elim v w i) (Sum.elim u s i) (x i)) *
      F (fun i => kpRankOneChartCoordinate (Sum.elim v w i) (x i))
  have hG : Integrable G (Measure.pi μ) :=
    integrable_kpWeightedChartIntegral (Sum.elim v w) (Sum.elim u s) (Sum.rec hu hs) hF
  have hGe : Integrable (fun z => G (e z))
      ((Measure.pi (fun i => μ (.inl i))).prod (Measure.pi (fun i => μ (.inr i)))) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hG
  change ∫ x, G x ∂Measure.pi μ = _
  rw [← he.integral_comp' G, integral_prod_symm (fun z => G (e z)) hGe]
  apply integral_congr_ae
  refine ae_of_all _ fun b => ?_
  let c := ∏ j, kpRankOneChartWeight (w j) (s j) (b j)
  change (∫ a, G (e (a, b)) ∂Measure.pi (fun i => μ (.inl i))) =
    c * kpWeightedChartIntegral v u (fun a => F (Sum.elim a
      (fun j => kpRankOneChartCoordinate (w j) (b j))))
  rw [kpWeightedChartIntegral, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  have hcoords :
      (fun i => kpRankOneChartCoordinate (Sum.elim v w i) (e (a, b) i)) =
        Sum.elim (fun i => kpRankOneChartCoordinate (v i) (a i))
          (fun j => kpRankOneChartCoordinate (w j) (b j)) := by
    funext i
    cases i <;> rfl
  dsimp only [G]
  rw [Fintype.prod_sum_type, hcoords]
  let d := ∏ i, kpRankOneChartWeight (v i) (u i) (a i)
  change d * c * _ = c * (d * _)
  ring

end Langlands.KazhdanPatterson
