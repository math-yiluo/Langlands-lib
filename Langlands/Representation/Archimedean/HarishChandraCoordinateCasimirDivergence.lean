import Langlands.HarmonicAnalysis.Distribution.LocalDensityDivergence
import Langlands.Representation.Archimedean.HarishChandraCasimirEnergy
import Langlands.Representation.Archimedean.HarishChandraUnimodular
import Langlands.Representation.Archimedean.LeftRegularCoordinateDensity

noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "Test" => ManifoldTestFunction I G

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The real part of a Fréchet differential is the differential of the real part. -/
theorem fderiv_re_comp_apply {u : F → ℂ} {p v : F} (hu : DifferentiableAt ℝ u p) :
    fderiv ℝ (fun q => (u q).re) p v = (fderiv ℝ u p v).re := by
  have h := (Complex.reCLM.hasFDerivAt.comp p hu.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h v

/-- The Casimir gradient of the real part of a test in chart coordinates. -/
def coordinateCasimirGradient (e : OpenPartialHomeomorph F G)
    (hclass : IsHarishChandraClass (G := G) I) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ 𝔤) (f : Test) (p : F) : F :=
  ∑ i : ι, (leftRegularDirectionalValue I ((harishChandraInvariantForm I hclass).dualBasis
    (harishChandraInvariantForm_nondegenerate I hclass) b i) f (e p)).re •
      coordinateLeftRegularField I e (b i) p

variable (e : OpenPartialHomeomorph F G)
  (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
  (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
  (hclass : IsHarishChandraClass (G := G) I) {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] in
include he in
private theorem contDiffOn_re_leftRegularDirectionalValue (X : 𝔤) (f : Test) :
    ContDiffOn ℝ ∞ (fun p => (leftRegularDirectionalValue I X f (e p)).re) e.source := by
  let g := leftRegularTestDerivative I X f
  exact Complex.reCLM.contDiff.comp_contDiffOn (g.contMDiff.comp_contMDiffOn he).contDiffOn

include he hs in
/-- The coordinate gradient is smooth on the chart domain. -/
theorem contDiffOn_coordinateCasimirGradient (b : Module.Basis ι ℝ 𝔤) (f : Test) :
    ContDiffOn ℝ ∞ (coordinateCasimirGradient I e hclass (ι := ι) b f) e.source :=
  ContDiffOn.sum fun i _ =>
    (contDiffOn_re_leftRegularDirectionalValue I e he _ f).smul
      (contDiffOn_coordinateLeftRegularField I e he hs (b i))

variable [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ F]
  {φ : F → G} (hφ : ContMDiff 𝓘(ℝ, F) I ∞ φ) (hφe : EqOn φ e e.source)

include he hs hφ hφe in
set_option maxHeartbeats 800000 in
/-- The real part of the Casimir, multiplied by the chart density, is
    the density-weighted divergence of its coordinate gradient. -/
theorem densityWeightedDivergence_coordinateCasimirGradient (L : F ≃L[ℝ] E)
    (b : Module.Basis ι ℝ 𝔤) (f : Test) {p : F} (hp : p ∈ e.source) :
    densityWeightedDivergence (rightCoordinateDensity I L φ)
      (coordinateCasimirGradient I e hclass (ι := ι) b f) p =
      rightCoordinateDensity I L φ p * ((leftCasimirTestAction I hclass f).val (e p)).re := by
  let ρ := rightCoordinateDensity I L φ
  let Ω : TopologicalSpace.Opens F := ⟨e.source, e.open_source⟩
  let d := (harishChandraInvariantForm I hclass).dualBasis
    (harishChandraInvariantForm_nondegenerate I hclass) b
  let g (i : ι) := leftRegularTestDerivative I (d i) f
  let V (i : ι) := coordinateLeftRegularField I e (b i)
  let β (i : ι) (q : F) := ((g i).val (e q)).re
  have hV (i : ι) : ContDiffOn ℝ ∞ (V i) Ω := contDiffOn_coordinateLeftRegularField I e he hs (b i)
  have hβ (i : ι) : ContDiffOn ℝ ∞ (β i) Ω := contDiffOn_re_leftRegularDirectionalValue I e he (d i) f
  have hW (q : F) (_ : q ∈ Ω) :
      coordinateCasimirGradient I e hclass b f q = ∑ i, β i q • V i q := rfl
  have hdiv (i : ι) : HasZeroWeightedDivergence Ω ρ (V i) :=
    hasZeroWeightedDivergence_coordinateLeftRegularField I e he hs hφ hφe L
      (absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hclass) (b i)
  have hd (i : ι) : fderiv ℝ (β i) p (V i p) =
      ((leftRegularTestDerivative I (b i) (g i)).val (e p)).re := by
    have hg := ((g i).contMDiff.comp_contMDiffOn he).contDiffOn.contDiffAt
      (e.open_source.mem_nhds hp)
    exact (fderiv_re_comp_apply (v := V i p) (hg.differentiableAt (by simp))).trans
      (congrArg Complex.re ((leftRegularDirectionalValue_coordinate I e he hs (b i)
        (g i).contMDiff hp).symm))
  have hsum : ((leftCasimirTestAction I hclass f).val (e p)).re =
      ∑ i, ((leftRegularTestDerivative I (b i) (g i)).val (e p)).re := by
    rw [leftCasimirTestAction_eq_sum I hclass b f]
    change (Complex.reLm (((∑ i, leftRegularTestDerivative I (b i) (g i) : Test) : G → ℂ) (e p))) = _
    rw [Submodule.coe_sum, Finset.sum_apply, map_sum]
    rfl
  change densityWeightedDivergence ρ (coordinateCasimirGradient I e hclass b f) p = _
  rw [densityWeightedDivergence_weightedSum_of_zero hV hβ hW hdiv hp, hsum]
  exact congrArg (ρ p * ·) (Finset.sum_congr rfl fun i _ => hd i)

end Langlands.Archimedean
