import Langlands.Representation.Archimedean.HarishChandraCoordinateCasimirDivergence
import Langlands.Representation.Archimedean.HarishChandraExponentialChartEnergy

noncomputable section

open Filter Function Set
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

omit [FiniteDimensional ℝ E] in
private theorem exists_manifoldTest_hasFDerivAt_chart {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (x : G) (e : OpenPartialHomeomorph F G) (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
    (hx : e.target ⊆ (extChartAt I x).source) {p : F} (hp : p ∈ e.source) (l : F →L[ℝ] ℝ) :
    ∃ g : Test, HasFDerivAt (g.val ∘ e) (Complex.ofRealCLM.comp l) p := by
  let Ω := localCoordinateDomain I x e
  have hΩ : (Ω : Set F) = e.source := coe_localCoordinateDomain_eq_source I x e hx
  obtain ⟨χ, hχs, hχc, hχd, _, hχp⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (e.open_source.mem_nhds hp)
  let q (z : F) := l z - l p
  have hq : HasFDerivAt q l p := l.hasFDerivAt.sub_const _
  have hχ := (hχd.differentiable (by simp) p).hasFDerivAt
  have hqd : ContDiff ℝ ∞ q := l.contDiff.sub contDiff_const
  let u : 𝓓(Ω, ℝ) :=
    ⟨fun z => χ z * q z, hχd.mul hqd,
      hχc.mul_right, tsupport_mul_subset_left.trans (hΩ.symm ▸ hχs)⟩
  let v : 𝓓(Ω, ℂ) := TestFunction.postcompCLM Complex.ofRealCLM u
  let g := ofLocalCoordinates I x e hs v
  refine ⟨g, ?_⟩
  have hu : HasFDerivAt (u : F → ℝ) l p := by
    have H := hχ.mul hq
    change HasFDerivAt (u : F → ℝ) (χ p • l + q p • fderiv ℝ χ p) p at H
    simpa [q, hχp] using H
  apply (Complex.ofRealCLM.hasFDerivAt.comp p hu).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with z hz
  change g.val (e z) = Complex.ofRealCLM (u z)
  rw [ofLocalCoordinates_apply_of_mem I x e hx hs v (e.map_source hz), e.left_inv hz]
  rfl

/-- The gradient of a real function in the fixed parameter, embedded in the
    product of the transverse and fixed spaces. -/
def fixedParameterCasimirGradient (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : Module.Basis κ ℝ (realAdjointFixedSubalgebra I a))
    (f : Params(a) → ℝ) (p : Params(a)) : Params(a) :=
  let d := (harishChandraFixedInvariantForm I hclass a).dualBasis
    (harishChandraFixedInvariantForm_nondegenerate I hclass a ha) c
  (0, ∑ i, fderiv ℝ (fun z : Fixed(a) => f (p.1, z)) p.2 (d i) • (c i : Fixed(a)))

/-- The real conjugation correction gradient in exponential chart coordinates. -/
def exponentialChartConjugationGradient (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (e : OpenPartialHomeomorph Params(a) G) (f : Test) (p : Params(a)) : Params(a) :=
  coordinateConjugationField I e
    (exponentialChartEnergyLift (E := E) I hclass a ha Complex.reLm f p) p

set_option maxHeartbeats 1300000 in
/-- The coordinate Casimir gradient splits into a fixed-parameter gradient
    and an infinitesimal conjugation field with variable generator. -/
theorem exists_coordinateCasimirGradient_split (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (e : OpenPartialHomeomorph Params(a) G)
    (he : ContMDiffOn 𝓘(ℝ, Params(a)) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, Params(a)) ∞ e.symm e.target)
    (hx : e.target ⊆ (extChartAt I a).source)
    (hφ : EqOn (fixedExponentialConjugationSlice I a) e e.source)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι ℝ 𝔤) (c : Module.Basis κ ℝ (realAdjointFixedSubalgebra I a)) :
    ∃ V : Set Fixed(a), IsOpen V ∧ 0 ∈ V ∧
      (∀ f : Test, ContDiffOn ℝ ∞ (exponentialChartEnergyLift I hclass a ha Complex.reLm f)
        (univ ×ˢ V)) ∧
      ∀ (f : Test) (p : Params(a)), p ∈ e.source → p.2 ∈ V →
        coordinateCasimirGradient I e hclass b f p =
          fixedParameterCasimirGradient I hclass a ha c (fun q => (f.val (e q)).re) p +
            exponentialChartConjugationGradient I hclass a ha e f p := by
  obtain ⟨V, hVo, hV₀, hVd, hV⟩ := exists_leftCasimirEnergy_fixedExponentialConjugationSlice I hclass a ha b
  refine ⟨V, hVo, hV₀, hVd Complex.reLm, ?_⟩
  intro f p hp hpV
  let grad := coordinateCasimirGradient I e hclass b f p
  let gradFixed := fixedParameterCasimirGradient I hclass a ha c (fun q => (f.val (e q)).re) p
  let W := exponentialChartConjugationGradient I hclass a ha e f p
  let φ := fixedExponentialConjugationSlice I a
  have hφp : φ p = e p := hφ hp
  have htest (l : Params(a) →L[ℝ] ℝ) : l grad = l (gradFixed + W) := by
    obtain ⟨g, hg⟩ := exists_manifoldTest_hasFDerivAt_chart I a e hs hx hp l
    let m := Complex.ofRealCLM.comp l
    have hAmbient : (leftCasimirEnergy I hclass b f g (e p)).re = l grad := by
      change Complex.reLm (leftCasimirEnergy I hclass b f g (e p)) = l grad
      simp only [leftCasimirEnergy, map_sum, grad, coordinateCasimirGradient, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [leftRegularDirectionalValue_coordinate I e he hs (b i) g.contMDiff hp, hg.fderiv]
      change (_ * (l (coordinateLeftRegularField I e (b i) p) : ℂ)).re = _
      simp [Complex.mul_re]
    let J (z : Fixed(a)) : Params(a) := (p.1, z)
    let J' := ContinuousLinearMap.inr ℝ Orbit(a) Fixed(a)
    have hJ : HasFDerivAt J J' p.2 :=
      (hasFDerivAt_const (p.1 : Orbit(a)) p.2).prodMk (hasFDerivAt_id p.2)
    have hφJ : (φ ∘ J) =ᶠ[𝓝 p.2] e ∘ J := by
      have hnear := hJ.continuousAt.eventually (e.open_source.mem_nhds hp)
      exact hnear.mono fun z hz => hφ hz
    let f₀ (z : Fixed(a)) := f.val (φ (J z))
    let g₀ (z : Fixed(a)) := g.val (φ (J z))
    have hg₀ : HasFDerivAt g₀ (m.comp J') p.2 := by
      have h : HasFDerivAt (g.val ∘ e) m (J p.2) := hg
      exact (h.comp p.2 hJ).congr_of_eventuallyEq (hφJ.mono fun z hz => congrArg g.val hz)
    have hJs : ContDiff ℝ ∞ J := contDiff_const.prodMk contDiff_id
    have hf₀ : DifferentiableAt ℝ f₀ p.2 :=
      ((f.contMDiff.comp ((contMDiff_fixedExponentialConjugationSlice I a).comp
        hJs.contMDiff)).mdifferentiable (by simp) p.2).differentiableAt
    have hfRe₀ : (fun z : Fixed(a) => (f₀ z).re) =ᶠ[𝓝 p.2]
        fun z => (f.val (e (J z))).re :=
      hφJ.mono fun _ hz => congrArg (fun y => (f.val y).re) hz
    have hfRe := hfRe₀.fderiv_eq (𝕜 := ℝ)
    have hFixed : (fixedSliceCasimirEnergy I hclass a ha f₀ g₀ p.2).re = l gradFixed := by
      let BF := harishChandraFixedInvariantForm I hclass a
      let hBF := harishChandraFixedInvariantForm_nondegenerate I hclass a ha
      let d := BF.dualBasis hBF c
      let bF (i : κ) : Fixed(a) := c i
      let dF (i : κ) : Fixed(a) := d i
      have hgSum (i : κ) : (fderiv ℝ g₀ p.2) (bF i) = (l (0, bF i) : ℂ) := by
        rw [hg₀.fderiv]
        rfl
      let lf : realAdjointFixedSubalgebra I a →ₗ[ℝ] ℂ := (fderiv ℝ f₀ p.2).toLinearMap
      let lg : realAdjointFixedSubalgebra I a →ₗ[ℝ] ℂ := (fderiv ℝ g₀ p.2).toLinearMap
      change Complex.reLm (inverseFormCovectorPairing BF hBF lf lg) = l gradFixed
      rw [inverseFormCovectorPairing_eq_sum BF hBF (harishChandraFixedInvariantForm_isSymm I hclass a)
        lf lg c]
      change Complex.reLm (∑ i, (fderiv ℝ f₀ p.2) (dF i) * (fderiv ℝ g₀ p.2) (bF i)) = l gradFixed
      rw [map_sum]
      have hgrad : gradFixed = ∑ i, fderiv ℝ (fun z : Fixed(a) => (f.val (e (J z))).re)
          p.2 (dF i) • ((0 : Orbit(a)), bF i) := by
        let q (i : κ) := fderiv ℝ (fun z : Fixed(a) => (f.val (e (J z))).re)
          p.2 (dF i)
        change J' (∑ i, q i • bF i) = ∑ i, q i • J' (bF i)
        simp only [map_sum, map_smul]
      rw [hgrad, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hgSum, map_smul, smul_eq_mul, ← hfRe, fderiv_re_comp_apply hf₀]
      simp [Complex.mul_re]
    have hLocal : (g.val ∘ e) ∘ e.symm =ᶠ[𝓝 (e p)] g.val := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with y hy
      exact congrArg g.val (e.right_inv hy)
    have hge : HasFDerivAt (g.val ∘ e) m (e.symm (e p)) := by rwa [e.left_inv hp]
    have hhs := (hs.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))).mdifferentiableAt (by simp)
    have hPull := (hge.hasMFDerivAt.comp (e p) hhs.hasMFDerivAt).mfderiv
    rw [hLocal.mfderiv_eq] at hPull
    let dG (y : G) : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) g.val y
    let conjVal (X : 𝔤) (y : G) : ℂ := dG y (conjugationTangent I X y)
    have hV' (X : 𝔤) :
        conjVal X (e p) = (l (coordinateConjugationField I e X p) : ℂ) :=
      DFunLike.congr_fun hPull (conjugationTangent I X (e p))
    have hr := congrArg Complex.re (hV f g p hpV)
    let X (z : ℂ →ₗ[ℝ] ℝ) : 𝔤 := exponentialChartEnergyLift (E := E) I hclass a ha z f p
    change (leftCasimirEnergy I hclass b f g (φ p)).re =
      (fixedSliceCasimirEnergy I hclass a ha f₀ g₀ p.2 +
        (conjVal (X Complex.reLm) (φ p) + Complex.I * conjVal (X Complex.imLm) (φ p))).re at hr
    rw [hφp, hV', hV'] at hr
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, hAmbient, hFixed] at hr
    exact hr.trans (map_add l gradFixed W).symm
  let B := Module.finBasis ℝ Params(a)
  apply B.repr.injective
  ext i
  exact htest (B.coord i).toContinuousLinearMap

end Langlands.Archimedean
