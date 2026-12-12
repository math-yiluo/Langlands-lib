import Langlands.Representation.Archimedean.AdjointSliceInfinitesimalInvariance
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceEigen
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceInfinitesimal

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction
open Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

private def exponentialOrbitConjugator (a : G) (x : Orbit(a)) : G :=
  boundarylessExponential (G := G) I x.val

private theorem contMDiff_exponentialOrbitConjugator (a : G) :
    ContMDiff 𝓘(ℝ, Orbit(a)) I ∞ (exponentialOrbitConjugator I a) :=
  (contMDiff_boundarylessExponential (G := G) I).comp (Orbit(a)).subtypeL.contDiff.contMDiff

/-- Subtract the generator of the transverse component from the fixed generator.
    Its coordinate conjugation field then acts only in the fixed parameter. -/
def exponentialSliceVerticalGenerator (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (X : Fixed(a))
    (p : Params(a)) : E :=
  X.val - rightLogarithmicDerivative I (exponentialOrbitConjugator I a) p.1
    (exponentialSliceOrbitAdjointField I a ha X p.1)

theorem contDiff_exponentialSliceVerticalGenerator (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (X : Fixed(a)) :
    ContDiff ℝ ∞ (exponentialSliceVerticalGenerator I a ha X) := by
  let A := exponentialOrbitConjugator I a
  let B := exponentialSliceOrbitAdjointField I a ha X
  let b := Module.finBasis ℝ Orbit(a)
  let coeff (i : Fin (Module.finrank ℝ Orbit(a))) (p : Params(a)) := b.repr (B p.1) i
  have hcoeff (i : Fin (Module.finrank ℝ Orbit(a))) : ContDiff ℝ ∞ (coeff i) :=
    (b.coord i).toContinuousLinearMap.contDiff.comp (B.contDiff.comp contDiff_fst)
  have hder : ContDiff ℝ ∞ (fun p : Params(a) =>
      rightLogarithmicDerivative I A p.1 (B p.1)) := by
    apply contDiffOn_univ.mp
    refine (ContDiffOn.sum (s := Finset.univ) fun i _ =>
      ((hcoeff i).smul ((contDiff_rightLogarithmicDerivative I A
        (contMDiff_exponentialOrbitConjugator I a) (b i)).comp contDiff_fst)).contDiffOn).congr ?_
    intro p _
    let M : Orbit(a) →L[ℝ] E :=
      mfderiv 𝓘(ℝ, Orbit(a)) I (fun q => A q * (A p.1)⁻¹) p.1
    change M (B p.1) = ∑ i, coeff i p • M (b i)
    rw [← Finset.sum_congr rfl (fun i _ => map_smul M (coeff i p) (b i)),
      ← map_sum, b.sum_repr]
  exact contDiff_const.sub hder

theorem coordinateConjugationField_exponentialSliceVerticalGenerator (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (e : OpenPartialHomeomorph Params(a) G)
    (hs : ContMDiffOn I 𝓘(ℝ, Params(a)) ∞ e.symm e.target)
    (hφ : EqOn (fixedExponentialConjugationSlice I a) e e.source)
    (X : Fixed(a)) {p : Params(a)} (hp : p ∈ e.source) :
    coordinateConjugationField I e (exponentialSliceVerticalGenerator (E := E) I a ha X p) p =
      verticalLinearField Orbit(a) (exponentialSliceFixedAdjointField I a ha X) p := by
  let A := exponentialOrbitConjugator I a
  let B (z : Fixed(a)) := translatedCentralizerExponential I a z
  let v := exponentialSliceOrbitAdjointField I a ha X p.1
  have hchart : EqOn e (fun q : Params(a) => A q.1 * B q.2 * (A q.1)⁻¹) e.source := hφ.symm
  have hA := coordinateConjugationField_rightLogarithmicDerivative I e hs A
    (contMDiff_exponentialOrbitConjugator I a) B hchart hp v
  let M : E →L[ℝ] Params(a) := coordinateConjugationFrame I e p
  change M (X.val - rightLogarithmicDerivative I A p.1 v) = _
  rw [map_sub]
  change coordinateConjugationField I e X.val p -
    coordinateConjugationField I e (rightLogarithmicDerivative (E := E) I A p.1 v) p = _
  rw [coordinateConjugationField_exponentialSlice I a ha e hs hφ X hp, hA,
    exponentialSliceInfinitesimalCoordinates_eq_blocks]
  change (v - v, exponentialSliceFixedAdjointField I a ha X p.2 - 0) =
    (0, exponentialSliceFixedAdjointField I a ha X p.2)
  rw [sub_self, sub_zero]

set_option maxHeartbeats 2600000 in
/-- The orbit factor of the density-normalized chart distribution is
    invariant under the infinitesimal adjoint fields of the fixed algebra. -/
theorem isInvariantUnderLinearFields_normalizedExponentialSliceFactor
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (e : PartialDiffeomorph 𝓘(ℝ, Params(a)) I Params(a) G ∞)
    (hx : e.target ⊆ (extChartAt I a).source)
    (hφ : EqOn (fixedExponentialConjugationSlice I a) e e.source)
    (L : Params(a) ≃L[ℝ] E)
    {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ} (hD : IsConjugationInvariantDistribution I D)
    (hρ : ContDiffOn ℝ ∞ (fixedExponentialSliceDensity I a L)
      (localCoordinateDomain I a e.toOpenPartialHomeomorph))
    (hpos : ∀ p ∈ localCoordinateDomain I a e.toOpenPartialHomeomorph,
      0 < fixedExponentialSliceDensity I a L p)
    {d : ℕ} (k : (Fin d → ℝ) ≃L[ℝ] Orbit(a)) {l r : ℝ} (hlr : l < r)
    {U : Opens Fixed(a)}
    {J : 𝓓(productTestDomain U (openIntervalBox d l r), ℝ) →L[ℝ]
      𝓓(localCoordinateDomain I a e.toOpenPartialHomeomorph, ℝ)}
    {S : 𝓓'(U, ℂ)} (hJ : ∀ f z t, J f (k t, z) = f (z, t))
    (hS : ∀ f, normalizedConjugationCoordinateDistribution I a e.toOpenPartialHomeomorph
      e.contMDiffOn_invFun hD hρ hpos (J f) = S (productFiberIntegralTest volume f)) :
    IsInvariantUnderLinearFields (exponentialSliceFixedAdjointField I a ha) S := by
  let e₀ := e.toOpenPartialHomeomorph
  let Ω := localCoordinateDomain I a e₀
  let ρ := fixedExponentialSliceDensity I a L
  let Box := openIntervalBox d l r
  let Q : Opens Orbit(a) := ⟨k.symm ⁻¹' (Box : Set (Fin d → ℝ)), Box.isOpen.preimage k.symm.continuous⟩
  let P := productTestDomain Q U
  let W := productTestDomain U Box
  have hP : P ≤ Ω := by
    intro p hp
    let q := (p.2, k.symm p.1)
    have hq : q ∈ W := ⟨hp.2, hp.1⟩
    obtain ⟨g, hgs, hgc, hgd, _, hg⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (W.isOpen.mem_nhds hq)
    let g₀ : 𝓓(W, ℝ) := ⟨g, hgd, hgc, hgs⟩
    have h := hJ g₀ p.2 (k.symm p.1)
    rw [k.apply_symm_apply] at h
    have hne : J g₀ p ≠ 0 := by
      change J g₀ (p.1, p.2) ≠ 0
      exact h.trans_ne (hg.trans_ne one_ne_zero)
    exact (J g₀).tsupport_subset (subset_tsupport _ hne)
  let K : Params(a) ≃L[ℝ] Fixed(a) × (Fin d → ℝ) :=
    (ContinuousLinearEquiv.prodComm ℝ Orbit(a) Fixed(a)).trans
      ((ContinuousLinearEquiv.refl ℝ Fixed(a)).prodCongr k.symm)
  have hK : K ⁻¹' (W : Set (Fixed(a) × (Fin d → ℝ))) = P := by
    ext p
    exact and_comm
  let J₀ := openLinearTestPullbackCLM K hK
  have hJ₀ (f : 𝓓(W, ℝ)) (z : Fixed(a)) (t : Fin d → ℝ) : J₀ f (k t, z) = f (z, t) := by
    rw [show J₀ f (k t, z) = f (z, k.symm (k t)) from openLinearTestPullbackCLM_apply K hK f _,
      k.symm_apply_apply]
  let T := normalizedConjugationCoordinateDistribution I a e₀ e.contMDiffOn_invFun hD hρ hpos
  let m : 𝓓(P, ℝ) →L[ℝ] 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ
  let R := restrictOpenDistribution hP T
  have hR (f : 𝓓(W, ℝ)) : R (J₀ f) = S (productFiberIntegralTest volume f) := by
    have hm (g : 𝓓(P, ℝ)) : (m g : Params(a) → ℝ) = g := by simp [m, hP]
    have hEq : m (J₀ f) = J f := by
      ext p
      have h := hJ f p.2 (k.symm p.1)
      have h₀ := hJ₀ f p.2 (k.symm p.1)
      rw [k.apply_symm_apply] at h h₀
      change (m (J₀ f) : Params(a) → ℝ) p = J f (p.1, p.2)
      rw [hm, h, ← h₀]
    change T (m (J₀ f)) = _
    rw [hEq]
    exact hS f
  have hdiv (X : 𝔤) : HasZeroWeightedDivergence Ω ρ (coordinateConjugationField I e₀ X) :=
    fun p hp => hasZeroWeightedDivergence_rightCoordinateDensity I e₀ e.contMDiffOn_toFun
      e.contMDiffOn_invFun (contMDiff_fixedExponentialConjugationSlice I a) hφ L
      (absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hclass) X p hp.1
  intro X
  apply ContinuousLinearMap.ext
  intro f
  let B := exponentialSliceFixedAdjointField I a ha X
  change S (vectorFieldDivergenceTest B.contDiff.contDiffOn f) = 0
  refine eval_sliceFactor_linearField_eq_zero k hlr hJ₀ hR B (fun g => ?_) f
  let C := exponentialSliceVerticalGenerator I a ha X
  have hC : ContDiffOn ℝ ∞ C P := (contDiff_exponentialSliceVerticalGenerator I a ha X).contDiffOn
  have hPs : (P : Set Params(a)) ⊆ e₀.source := fun _ h => (hP h).1
  let hV := contDiffOn_coordinateConjugationField_variable I e₀
    e.contMDiffOn_toFun e.contMDiffOn_invFun hPs hC
  have hzero : R (vectorFieldDivergenceTest hV g) = 0 :=
    eval_densityNormalizedCoordinate_conjugationDivergence_eq_zero I e₀ e.contMDiffOn_toFun
      e.contMDiffOn_invFun a hx hD hρ hpos hdiv hP hC g
  have hfield : EqOn (fun p => coordinateConjugationField I e₀ (C p) p)
      (verticalLinearField Orbit(a) B) P :=
    fun _ hp => coordinateConjugationField_exponentialSliceVerticalGenerator I a ha e₀
      e.contMDiffOn_invFun hφ X (hPs hp)
  have heq : vectorFieldDivergenceTest hV g =
      vectorFieldDivergenceTest (verticalLinearField Orbit(a) B).contDiff.contDiffOn g := by
    ext p
    by_cases hp : p ∈ P
    · have hloc := Filter.mem_of_superset (P.isOpen.mem_nhds hp) hfield
      rw [vectorFieldDivergenceTest_apply, vectorFieldDivergenceTest_apply]
      exact congrArg₂ (fun v d => -(fderiv ℝ g p v + g p * d)) (hfield hp)
        (congrArg (fun A : Params(a) →L[ℝ] Params(a) => LinearMap.trace ℝ Params(a) A.toLinearMap)
          (Filter.EventuallyEq.fderiv_eq hloc))
    · rw [TestFunction.zero_on_compl _ hp, TestFunction.zero_on_compl _ hp]
  rwa [heq] at hzero

end Langlands.Archimedean
