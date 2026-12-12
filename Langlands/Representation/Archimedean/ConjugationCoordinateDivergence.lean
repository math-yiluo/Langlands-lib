import Langlands.HarmonicAnalysis.Distribution.LocalDensityDivergence
import Langlands.Representation.Archimedean.ConjugationCoordinateDistribution

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction
open Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  (e : OpenPartialHomeomorph F G)

/-- The linear map from infinitesimal conjugation parameters to their
    coordinate tangent vectors at a chart point. -/
def coordinateConjugationFrame (p : F) : GroupLieAlgebra I G →L[ℝ] F :=
  (mfderiv I 𝓘(ℝ, F) e.symm (e p)).comp
    (mfderiv I I (fun g : G => g * e p * g⁻¹) 1)

omit [LieGroup I ∞ G] in
theorem coordinateConjugationFrame_apply (X : GroupLieAlgebra I G) (p : F) :
    coordinateConjugationFrame I e p X = coordinateConjugationField I e X p := rfl

variable [FiniteDimensional ℝ E]
  (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
  (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)

omit [LieGroup I ∞ G] in
private theorem coordinateConjugationField_eq_sum (X : E) (p : F) :
    coordinateConjugationField I e X p =
      ∑ i, (Module.finBasis ℝ E).repr X i •
        coordinateConjugationField I e (Module.finBasis ℝ E i) p := by
  let b := Module.finBasis ℝ E
  let N : E →L[ℝ] F := coordinateConjugationFrame I e p
  have h := congrArg N (b.sum_repr X)
  rw [map_sum] at h
  exact h.symm.trans (Finset.sum_congr rfl fun i _ => map_smul N _ _)

include he hs in
/-- Smoothly varying conjugation generators give smooth coordinate fields. -/
theorem contDiffOn_coordinateConjugationField_variable {U : Opens F}
    (hU : (U : Set F) ⊆ e.source) {X : F → E} (hX : ContDiffOn ℝ ∞ X U) :
    ContDiffOn ℝ ∞ (fun p => coordinateConjugationField I e (X p) p) U := by
  let b := Module.finBasis ℝ E
  refine (ContDiffOn.sum (s := Finset.univ) fun i _ =>
    (((b.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn hX).smul
      ((contDiffOn_coordinateConjugationField I e he hs (b i)).mono hU))).congr ?_
  intro p _
  exact coordinateConjugationField_eq_sum I e (X p) p

variable [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ F]
  (x : G) (hx : e.target ⊆ (extChartAt I x).source)

local notation "Ω" => localCoordinateDomain I x e

include he hs hx in
set_option maxHeartbeats 2500000 in
/-- On every smaller open chart domain, the normalized conjugation-invariant
    distribution annihilates the divergence transpose for a smoothly varying
    infinitesimal conjugation generator. -/
theorem eval_densityNormalizedCoordinate_conjugationDivergence_eq_zero
    {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ} (hD : IsConjugationInvariantDistribution I D)
    {ρ : F → ℝ} (hρ : ContDiffOn ℝ ∞ ρ Ω) (hpos : ∀ p ∈ Ω, 0 < ρ p)
    (hdiv : ∀ X : GroupLieAlgebra I G, HasZeroWeightedDivergence Ω ρ (coordinateConjugationField I e X))
    {U : Opens F} (hU : U ≤ Ω) {X : F → E} (hX : ContDiffOn ℝ ∞ X U)
    (f : 𝓓(U, ℝ)) :
    let hUs : (U : Set F) ⊆ e.source := fun _ h => (hU h).1
    let hW := contDiffOn_coordinateConjugationField_variable I e he hs hUs hX
    let T := localDensityNormalizedDistribution hρ hpos
      (complexDistributionRealTests (hD.1.localCoordinatesCLM I x e hs))
    restrictOpenDistribution hU T (vectorFieldDivergenceTest hW f) = 0 := by
  intro hUs hW T
  let b := Module.finBasis ℝ E
  let V (i : Fin (Module.finrank ℝ E)) := coordinateConjugationField I e (b i)
  let β (i : Fin (Module.finrank ℝ E)) (p : F) := b.repr (X p) i
  have hV (i : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (V i) Ω :=
    (contDiffOn_coordinateConjugationField I e he hs (b i)).mono fun _ h => h.1
  have hβ (i : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (β i) U :=
    (b.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn hX
  let T₀ := complexDistributionRealTests (hD.1.localCoordinatesCLM I x e hs)
  have hInv₀ (i : Fin (Module.finrank ℝ E)) (q : 𝓓(Ω, ℝ)) :
      T₀ (smoothRealVectorFieldTestCLM (hV i) q) = 0 := by
    have h := hD.eval_coordinateConjugationField_realTests_eq_zero I e he hs x hx (b i) q
    have hq : smoothRealVectorFieldTestCLM (hV i) q = smoothVectorFieldDerivativeTest (hV i) q := by
      ext p
      rw [smoothRealVectorFieldTestCLM_apply, smoothVectorFieldDerivativeTest_apply]
    exact (congrArg T₀ hq).trans h
  have hInv (i : Fin (Module.finrank ℝ E)) (q : 𝓓(Ω, ℝ)) :
      T (vectorFieldDivergenceTest (hV i) q) = 0 :=
    eval_localDensityNormalizedDistribution_vectorFieldDivergenceTest_eq_zero T₀ hρ hpos
      (hV i) (hdiv (b i)) (hInv₀ i) q
  let m : 𝓓(U, ℝ) →L[ℝ] 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ
  have hm (q : 𝓓(U, ℝ)) : (m q : F → ℝ) = q := by simp [m, hU]
  have hR (i : Fin (Module.finrank ℝ E)) (q : 𝓓(U, ℝ)) :
      restrictOpenDistribution hU T (vectorFieldDivergenceTest ((hV i).mono hU) q) = 0 := by
    have heq : m (vectorFieldDivergenceTest ((hV i).mono hU) q) =
        vectorFieldDivergenceTest (hV i) (m q) := by
      ext p
      change (m (vectorFieldDivergenceTest ((hV i).mono hU) q) : F → ℝ) p = _
      rw [hm, vectorFieldDivergenceTest_apply, vectorFieldDivergenceTest_apply, hm q]
    change T (m (vectorFieldDivergenceTest ((hV i).mono hU) q)) = 0
    rw [heq]
    exact hInv i _
  exact eval_vectorFieldDivergenceTest_eq_zero_of_weighted (fun i => (hV i).mono hU)
    hβ hW (fun p _ => coordinateConjugationField_eq_sum I e (X p) p)
    (restrictOpenDistribution hU T) hR f

end Langlands.Archimedean
