import Langlands.HarmonicAnalysis.Distribution.LinearTestCoordinates
import Langlands.Representation.Archimedean.ConjugationCoordinateDivergence
import Langlands.Representation.Archimedean.HarishChandraExponentialChartGradient
import Langlands.Representation.Archimedean.HarishChandraRealCoordinateCasimir
import Langlands.Representation.Archimedean.NormalizedConjugationSlice

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Analysis Langlands.Analysis.ManifoldTestFunction
open Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "Test" => ManifoldTestFunction I G
private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

/-- Take the fixed-parameter quadratic gradient of a test, multiply it
    by the density, and take its divergence. -/
def fixedParameterDensityCasimirTest
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ ℝ (realAdjointFixedSubalgebra I a))
    {U : Opens Params(a)} {ρ : Params(a) → ℝ} (hρ : ContDiffOn ℝ ∞ ρ U) :
    𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  let d := (harishChandraFixedInvariantForm I hclass a).dualBasis
    (harishChandraFixedInvariantForm_nondegenerate I hclass a ha) c
  let dF (i : κ) : Fixed(a) := d i
  let cF (i : κ) : Fixed(a) := c i
  let w (i : κ) : Params(a) := (0, dF i)
  let v (i : κ) : Params(a) := (0, cF i)
  ∑ i : κ, (TestFunction.lineDerivCLM ℝ (v i) : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ)).comp
    ((localScalarMultiplierCLM hρ).comp (TestFunction.lineDerivCLM ℝ (w i)))

omit [I.Boundaryless] [T2Space G] in
set_option maxHeartbeats 1000000 in
theorem fixedParameterDensityCasimirTest_apply
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ ℝ (realAdjointFixedSubalgebra I a))
    {U : Opens Params(a)} {ρ : Params(a) → ℝ} (hρ : ContDiffOn ℝ ∞ ρ U)
    (u : 𝓓(U, ℝ)) {p : Params(a)} (hp : p ∈ U) :
    fixedParameterDensityCasimirTest I hclass a ha c hρ u p =
      densityWeightedDivergence ρ (fixedParameterCasimirGradient I hclass a ha c u) p := by
  let d := (harishChandraFixedInvariantForm I hclass a).dualBasis
    (harishChandraFixedInvariantForm_nondegenerate I hclass a ha) c
  let dF (i : κ) : Fixed(a) := d i
  let cF (i : κ) : Fixed(a) := c i
  let w (i : κ) : Params(a) := (0, dF i)
  let v (i : κ) : Params(a) := (0, cF i)
  let β (i : κ) : 𝓓(U, ℝ) := TestFunction.lineDerivCLM ℝ (w i) u
  let V (i : κ) (_ : Params(a)) := v i
  have hβ (i : κ) : ContDiffOn ℝ ∞ (β i) U := (β i).contDiff.contDiffOn
  have hgrad (r : Params(a)) (_ : r ∈ U) :
      fixedParameterCasimirGradient I hclass a ha c u r = ∑ i, β i r • V i r := by
    let J (z : Fixed(a)) : Params(a) := (r.1, z)
    let J' := ContinuousLinearMap.inr ℝ Orbit(a) Fixed(a)
    have hJ : HasFDerivAt J J' r.2 :=
      (hasFDerivAt_const (r.1 : Orbit(a)) r.2).prodMk (hasFDerivAt_id r.2)
    have hu : HasFDerivAt (u : Params(a) → ℝ) (fderiv ℝ (u : Params(a) → ℝ) r) (J r.2) :=
      (u.contDiff.differentiable (by simp) r).hasFDerivAt
    have hd (i : κ) : (fderiv ℝ (fun z : Fixed(a) => u (J z)) r.2) (dF i) = β i r :=
      (DFunLike.congr_fun (hu.comp r.2 hJ).fderiv (dF i)).trans
        (lineDerivCLM_smoothTest_apply (w i) u r).symm
    change J' (∑ i, (fderiv ℝ (fun z : Fixed(a) => u (J z)) r.2)
      (dF i) • cF i) = ∑ i, β i r • J' (cF i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hd]
  have hdiv :
      densityWeightedDivergence ρ (fixedParameterCasimirGradient I hclass a ha c u) p =
        ∑ i, (ρ p * fderiv ℝ (β i) p (v i) + β i p * fderiv ℝ ρ p (v i)) := by
    rw [densityWeightedDivergence_weightedSum (fun _ => contDiffOn_const) hβ hgrad hp]
    apply Finset.sum_congr rfl
    intro i _
    simp [densityWeightedDivergence, vectorFieldDivergence, v]
  rw [hdiv]
  change ((∑ i, (TestFunction.lineDerivCLM ℝ (v i)).comp
    ((localScalarMultiplierCLM hρ).comp (TestFunction.lineDerivCLM ℝ (w i)))) u) p = _
  simp only [sum_apply, ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [lineDerivCLM_smoothTest_apply]
  have hmul : (localScalarMultiplierCLM hρ (β i) : Params(a) → ℝ) = (β i : Params(a) → ℝ) * ρ :=
    funext (localScalarMultiplierCLM_apply hρ (β i))
  have hρ' := ((hρ.contDiffAt (U.isOpen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hβ' := ((β i).contDiff.differentiable (by simp) p).hasFDerivAt
  change fderiv ℝ (localScalarMultiplierCLM hρ (β i) : Params(a) → ℝ) p (v i) = _
  rw [hmul, (hβ'.mul hρ').fderiv]
  exact add_comm _ _

private theorem densityWeightedDivergence_eq_add_of_eventuallyEq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {ρ : F → ℝ} {W A B : F → F} {p : F} (heq : W =ᶠ[𝓝 p] A + B)
    (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) :
    densityWeightedDivergence ρ W p =
      densityWeightedDivergence ρ A p + densityWeightedDivergence ρ B p := by
  unfold densityWeightedDivergence vectorFieldDivergence
  rw [heq.eq_of_nhds, heq.fderiv_eq, (hA.hasFDerivAt.add hB.hasFDerivAt).fderiv,
    ContinuousLinearMap.toLinearMap_add, map_add]
  change fderiv ℝ ρ p (A p + B p) + ρ p * _ = _
  rw [map_add, mul_add]
  abel

private theorem exponentialChartEnergyLift_eq_zero_of_notMem_tsupport
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (f : Test) (p : Params(a)) (hp : fixedExponentialConjugationSlice I a p ∉ tsupport (f : G → ℂ)) :
    exponentialChartEnergyLift I hclass a ha Complex.reLm f p = 0 := by
  let y := fixedExponentialConjugationSlice I a p
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hq : (fun z => f.val (z * y)) =ᶠ[𝓝 (1 : G)] fun _ => 0 := by
    have h : Tendsto (fun z : G => z * y) (𝓝 1) (𝓝 (1 * y)) :=
      (continuous_id.mul (continuous_const (y := y))).continuousAt
    rw [one_mul] at h
    exact (h.eventually ((isClosed_tsupport (f : G → ℂ)).isOpen_compl.mem_nhds hp)).mono fun _ hz =>
      image_eq_zero_of_notMem_tsupport hz
  have hd : rightTranslatedDifferential I f y = 0 := by
    have h := hq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℂ))
    rw [mfderiv_const, ContinuousLinearMap.comp_zero] at h
    exact h
  unfold exponentialChartEnergyLift exponentialSliceEnergyLift
  let K : E →L[ℝ] E := groupTangentConjugation I (boundarylessExponential (G := G) I p.1.val)
  let l : 𝔤 →ₗ[ℝ] ℂ := ((rightTranslatedDifferential I f y).comp K).toLinearMap
  have hl : l = 0 := by
    change ((rightTranslatedDifferential I f y).comp K).toLinearMap = (0 : E →ₗ[ℝ] ℂ)
    rw [hd, ContinuousLinearMap.zero_comp, ContinuousLinearMap.toLinearMap_zero]
  change K (exponentialSliceSymbolLift (E := E) I a ha p.2
    (covectorRepresenter (V := 𝔤) (harishChandraInvariantForm I hclass)
      (harishChandraInvariantForm_nondegenerate I hclass) Complex.reLm l)) = 0
  rw [hl]
  simp [covectorRepresenter]
  exact (congrArg K ((exponentialSliceSymbolLift I a ha p.2).map_zero)).trans (K.map_zero)

private theorem exists_chartCutoff_eq_one_near_support {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Opens F} (u : 𝓓(U, ℝ)) :
    ∃ χ : 𝓓(U, ℝ), ∀ p ∈ tsupport (u : F → ℝ), (χ : F → ℝ) =ᶠ[𝓝 p] fun _ => 1 := by
  obtain ⟨K, hK, hKu, hKU⟩ :=
    exists_compact_between u.hasCompactSupport U.isOpen u.tsupport_subset
  obtain ⟨χ, hχ, hzero, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, F)) (n := ⊤) (isClosed_tsupport (u : F → ℝ)) hKu
  have hχs : tsupport (χ : F → ℝ) ⊆ K :=
    closure_minimal (fun x hx => by
      by_contra hn
      exact hx (hzero x hn)) hK.isClosed
  refine ⟨⟨χ, χ.contMDiff.contDiff, hK.of_isClosed_subset (isClosed_tsupport _) hχs, hχs.trans hKU⟩,
    fun _ hp => nhds_le_nhdsSet hp hχ⟩

set_option maxHeartbeats 3500000 in
/-- In the density normalization, the group Casimir on a real chart test
    evaluates as the divergence of its density-weighted fixed gradient. -/
theorem exists_eval_normalizedExponentialChart_fixedParameterDensityCasimir
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (e : OpenPartialHomeomorph Params(a) G)
    (he : ContMDiffOn 𝓘(ℝ, Params(a)) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, Params(a)) ∞ e.symm e.target)
    (hx : e.target ⊆ (extChartAt I a).source)
    (hφ : EqOn (fixedExponentialConjugationSlice I a) e e.source)
    (L : Params(a) ≃L[ℝ] E)
    {D : Test →ₗ[ℂ] ℂ} (hD : IsConjugationInvariantDistribution I D)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ ℝ (realAdjointFixedSubalgebra I a))
    (hρ : ContDiffOn ℝ ∞ (fixedExponentialSliceDensity I a L) (localCoordinateDomain I a e))
    (hpos : ∀ p ∈ localCoordinateDomain I a e, 0 < fixedExponentialSliceDensity I a L p) :
    ∃ V : Set Fixed(a), IsOpen V ∧ 0 ∈ V ∧
      ∀ {U : Opens Params(a)} (hU : U ≤ localCoordinateDomain I a e) (_ : (U : Set Params(a)) ⊆ univ ×ˢ V)
        (u : 𝓓(U, ℝ)),
        let T := normalizedConjugationCoordinateDistribution I a e hs hD hρ hpos
        let f := ofRealLocalCoordinates I a e hs (TestFunction.monoCLM ℝ u)
        restrictOpenDistribution hU T (fixedParameterDensityCasimirTest I hclass a ha c (hρ.mono hU) u) =
          D (leftCasimirTestAction I hclass f) := by
  let Ω := localCoordinateDomain I a e
  let φ := fixedExponentialConjugationSlice I a
  let ρ := fixedExponentialSliceDensity I a L
  let T := normalizedConjugationCoordinateDistribution I a e hs hD hρ hpos
  let b := Module.finBasis ℝ 𝔤
  obtain ⟨V, hVo, hV₀, hVd, hV⟩ := exists_coordinateCasimirGradient_split I hclass a ha e he hs hx hφ b c
  refine ⟨V, hVo, hV₀, ?_⟩
  intro U hU hUV u
  let m : 𝓓(U, ℝ) →L[ℝ] 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ
  have hU₀ : U ≤ Ω := hU
  have hm (q : 𝓓(U, ℝ)) : (m q : Params(a) → ℝ) = q := by simp [m, hU₀]
  let f := ofRealLocalCoordinates I a e hs (m u)
  let r := realLocalCoordinateCasimirTest I a e hx he hs hclass (m u)
  let X := exponentialChartEnergyLift I hclass a ha Complex.reLm f
  let W := exponentialChartConjugationGradient I hclass a ha e f
  have hUs : (U : Set Params(a)) ⊆ e.source := fun _ h => (hU h).1
  have hX : ContDiffOn ℝ ∞ X U := (hVd f).mono hUV
  have hW : ContDiffOn ℝ ∞ W U := contDiffOn_coordinateConjugationField_variable I e he hs hUs hX
  have hfChart : EqOn (fun p => (f.val (e p)).re) u e.source := by
    intro p hp
    have h := ofRealLocalCoordinates_apply I a e hx hs (m u) hp
    exact (congrArg Complex.re h).trans (congrFun (hm u) p)
  have hKs : tsupport (f : G → ℂ) ⊆ e '' tsupport (u : Params(a) → ℝ) := by
    have h := tsupport_ofRealLocalCoordinates_subset I a e hx hs (m u)
    rwa [hm u] at h
  have hfOut {p : Params(a)} (hp : p ∈ e.source) (hK : p ∉ tsupport (u : Params(a) → ℝ)) :
      e p ∉ tsupport (f : G → ℂ) := by
    intro hh
    obtain ⟨q, hq, heq⟩ := hKs hh
    exact hK ((e.injOn (hUs (u.tsupport_subset hq)) hp heq) ▸ hq)
  have hWOut {p : Params(a)} (hp : p ∈ U) (hK : p ∉ tsupport (u : Params(a) → ℝ)) :
      W p = 0 := by
    have hp' : φ p = e p := hφ (hUs hp)
    have hnot : φ p ∉ tsupport (f : G → ℂ) := by
      rw [hp']
      exact hfOut (hUs hp) hK
    have h := exponentialChartEnergyLift_eq_zero_of_notMem_tsupport I hclass a ha f p hnot
    change coordinateConjugationField I e (X p) p = 0
    have hX₀ : X p = 0 := h
    exact (coordinateConjugationFrame_apply I e (X p) p).symm.trans
      ((congrArg (coordinateConjugationFrame I e p) hX₀).trans (map_zero _))
  obtain ⟨χ, hχ⟩ := exists_chartCutoff_eq_one_near_support u
  let χρ := localScalarMultiplierCLM (hρ.mono hU) χ
  let C := vectorFieldDivergenceTest hW χρ
  let R := fixedParameterDensityCasimirTest I hclass a ha c (hρ.mono hU) u
  have hC (p : Params(a)) (hp : p ∈ U) : densityWeightedDivergence ρ W p = -C p := by
    by_cases hK : p ∈ tsupport (u : Params(a) → ℝ)
    · have hχρ : (χρ : Params(a) → ℝ) =ᶠ[𝓝 p] ρ :=
        (hχ p hK).mono fun q hq => by
          change χ q * ρ q = ρ q
          rw [hq, one_mul]
      change densityWeightedDivergence ρ W p = -vectorFieldDivergenceTest hW χρ p
      rw [vectorFieldDivergenceTest_apply, neg_neg, hχρ.fderiv_eq, hχρ.eq_of_nhds]
      rfl
    · have hW₀ : W =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [U.isOpen.mem_nhds hp, (isClosed_tsupport (u : Params(a) → ℝ)).isOpen_compl.mem_nhds hK]
          with q hq hqK
        exact hWOut hq hqK
      change densityWeightedDivergence ρ W p = -vectorFieldDivergenceTest hW χρ p
      simp [densityWeightedDivergence, vectorFieldDivergence, hW₀.eq_of_nhds, hW₀.fderiv_eq]
  let GF := fixedParameterCasimirGradient I hclass a ha c (u : Params(a) → ℝ)
  let G₀ := coordinateCasimirGradient I e hclass b f
  have hsplit (p : Params(a)) (hp : p ∈ U) : G₀ p = GF p + W p := by
    have h := hV f p (hUs hp) (hUV hp).2
    let J (z : Fixed(a)) : Params(a) := (p.1, z)
    have hJ : Continuous J := continuous_const.prodMk continuous_id
    have hEq : (fun z : Fixed(a) => (f.val (e (J z))).re) =ᶠ[𝓝 p.2] fun z => u (J z) :=
      (hJ.continuousAt.eventually (e.open_source.mem_nhds (hUs hp))).mono fun _ hz => hfChart hz
    have hgrad : fixedParameterCasimirGradient I hclass a ha c (fun q => (f.val (e q)).re) p = GF p := by
      unfold GF fixedParameterCasimirGradient
      rw [show (fun z : Fixed(a) => (f.val (e (p.1, z))).re) = fun z => (f.val (e (J z))).re from rfl,
        hEq.fderiv_eq (𝕜 := ℝ)]
    exact h.trans (congrArg (· + W p) hgrad)
  have hDivergence (p : Params(a)) (hp : p ∈ U) :
      densityWeightedDivergence ρ G₀ p = densityWeightedDivergence ρ GF p + densityWeightedDivergence ρ W p := by
    have hsum : G₀ =ᶠ[𝓝 p] GF + W := by
      filter_upwards [U.isOpen.mem_nhds hp] with q hq
      exact hsplit q hq
    have hsub : GF =ᶠ[𝓝 p] G₀ - W :=
      hsum.mono fun q hq => eq_sub_iff_add_eq.mpr hq.symm
    have hG := ((contDiffOn_coordinateCasimirGradient I e he hs hclass b f).contDiffAt
      (e.open_source.mem_nhds (hUs hp))).differentiableAt (by simp)
    have hW' := (hW.contDiffAt (U.isOpen.mem_nhds hp)).differentiableAt (by simp)
    exact densityWeightedDivergence_eq_add_of_eventuallyEq hsum ((hG.sub hW').congr_of_eventuallyEq hsub) hW'
  have heq : localScalarMultiplierCLM hρ r = m (R - C) := by
    ext p
    change (localScalarMultiplierCLM hρ r : Params(a) → ℝ) p = (m (R - C) : Params(a) → ℝ) p
    rw [hm, localScalarMultiplierCLM_apply]
    by_cases hp : p ∈ U
    · have hrp := realLocalCoordinateCasimirTest_apply I a e hx he hs hclass (m u) (hUs hp)
      change r p = ((leftCasimirTestAction I hclass f).val (e p)).re at hrp
      have hA := densityWeightedDivergence_coordinateCasimirGradient I e he hs hclass
        (contMDiff_fixedExponentialConjugationSlice I a) hφ L b f (hUs hp)
      change densityWeightedDivergence ρ G₀ p = ρ p * ((leftCasimirTestAction I hclass f).val (e p)).re at hA
      rw [hrp, mul_comm, ← hA, hDivergence p hp, hC p hp]
      rw [← fixedParameterDensityCasimirTest_apply I hclass a ha c (hρ.mono hU) u hp]
      rfl
    · have hr₀ : r p = 0 := by
        by_cases hp' : p ∈ e.source
        · have hsupp := tsupport_leftRegularTestEnvelopingAction_subset I (harishChandraCasimir I hclass) f
          have hnot : e p ∉ tsupport (leftCasimirTestAction I hclass f : G → ℂ) :=
            fun h => hfOut hp' (fun hK => hp (u.tsupport_subset hK)) (hsupp h)
          change realLocalCoordinateCasimirTest I a e hx he hs hclass (m u) p = 0
          rw [realLocalCoordinateCasimirTest_apply I a e hx he hs hclass (m u) hp']
          exact congrArg Complex.re (image_eq_zero_of_notMem_tsupport hnot)
        · exact r.zero_on_compl (fun h => hp' h.1)
      rw [hr₀, zero_mul, (R - C).zero_on_compl hp]
      rfl
  have hdiv (Z : 𝔤) : HasZeroWeightedDivergence Ω ρ (coordinateConjugationField I e Z) :=
    fun p hp => hasZeroWeightedDivergence_rightCoordinateDensity I e he hs
      (contMDiff_fixedExponentialConjugationSlice I a) hφ L
      (absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hclass) Z p hp.1
  have hkill : restrictOpenDistribution hU T C = 0 :=
    eval_densityNormalizedCoordinate_conjugationDivergence_eq_zero I e he hs a hx
      hD hρ hpos hdiv hU hX χρ
  change restrictOpenDistribution hU T R = D (leftCasimirTestAction I hclass f)
  calc
    _ = restrictOpenDistribution hU T (R - C) := by rw [map_sub, hkill, sub_zero]
    _ = T (localScalarMultiplierCLM hρ r) := (congrArg T heq).symm
    _ = complexDistributionRealTests (hD.1.localCoordinatesCLM I a e hs) r :=
      localDensityNormalizedDistribution_eval_mul hρ hpos _ r
    _ = D (ofRealLocalCoordinates I a e hs r) := rfl
    _ = _ := congrArg D (ofRealLocalCoordinates_realLocalCoordinateCasimirTest I a e hx he hs hclass (m u))

end Langlands.Archimedean
