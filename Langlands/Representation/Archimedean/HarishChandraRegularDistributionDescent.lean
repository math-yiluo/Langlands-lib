import Langlands.Representation.Archimedean.ConjugationInvariantCoordinateDensity
import Langlands.Representation.Archimedean.HarishChandraUnimodular
import Langlands.Representation.Archimedean.NormalizedConjugationSlice
import Langlands.Representation.Archimedean.RegularAdjointFixedPolynomial

/-! # Local descent at Harish-Chandra regular elements -/

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction
open Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

local notation "Orbit(" g ")" => LinearMap.range (conjugationDifference I g)
local notation "Slice(" g ")" => LinearMap.ker (conjugationDifference I g)
local notation "Parameters(" g ")" => Orbit(g) × Slice(g)

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- At a regular point the product conjugation map gives a partial
    diffeomorphism with target in the regular part of the ordinary chart. -/
theorem exists_regularConjugationPartialDiffeomorph
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    (g : G) (hg : IsHarishChandraRegular I g) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, Parameters(g)) I Parameters(g) G ∞,
      0 ∈ e.source ∧
      e.target ⊆ (extChartAt I g).source ∩ { x : G | IsHarishChandraRegular I x } ∧
        EqOn (boundarylessConjugationSlice I g) e e.source := by
  obtain ⟨e, h0, he⟩ :=
    isLocalDiffeomorphAt_boundarylessConjugationSlice I g
      (isCompl_conjugationDifference_of_isHarishChandraRegular I hG μ g hg)
  let U := (extChartAt I g).source ∩ { x : G | IsHarishChandraRegular I x }
  have hU : IsOpen U := (isOpen_extChartAt_source (I := I) g).inter
    (isOpen_setOf_isHarishChandraRegular I)
  let e' := (e.toOpenPartialHomeomorph.symm.restrOpen U hU).symm
  have htarget : e'.target = e.target ∩ U := rfl
  have hsource : e'.source ⊆ e.source := fun _ h ↦ h.1
  have h00 : e (0 : Parameters(g)) = g := (he h0).symm.trans (boundarylessConjugationSlice_zero I g)
  have hg' : g ∈ e.target := by
    change g ∈ e.toOpenPartialHomeomorph.target
    simpa only [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, h00] using
      e.toOpenPartialHomeomorph.map_source h0
  have h0' : (0 : Parameters(g)) ∈ e'.source := by
    have hg'' : g ∈ e'.target := by
      rw [htarget]
      exact ⟨hg', mem_extChartAt_source g, hg⟩
    have hinv : e'.symm g = 0 := calc
      e'.symm g = e.toOpenPartialHomeomorph.symm g := rfl
      _ = e.toOpenPartialHomeomorph.symm (e 0) := congrArg e.toOpenPartialHomeomorph.symm h00.symm
      _ = 0 := e.toOpenPartialHomeomorph.left_inv h0
    simpa only [hinv] using e'.map_target hg''
  have htarget₁ : e'.target ⊆ e.target := by rw [htarget]; exact inter_subset_left
  have htarget₂ : e'.target ⊆ U := by rw [htarget]; exact inter_subset_right
  refine ⟨{
    toPartialEquiv := e'.toPartialEquiv
    open_source := e'.open_source
    open_target := e'.open_target
    contMDiffOn_toFun := e.contMDiffOn_toFun.mono hsource
    contMDiffOn_invFun := e.contMDiffOn_invFun.mono htarget₁ },
    h0', htarget₂, fun _ hp ↦ he (hsource hp)⟩

/-- The right coordinate density of the conjugation chart, normalized by the
linear equivalence from the range and kernel of the infinitesimal orbit map. -/
def conjugationSliceDensity (g : G) (hcomp : IsCompl Orbit(g) Slice(g)) : Parameters(g) → ℝ :=
  let L := (Langlands.LinearAlgebra.rangeKerSliceEquiv (conjugationDifference I g)
    hcomp).toContinuousLinearEquiv
  rightCoordinateDensity I L (boundarylessConjugationSlice I g)

private theorem exists_productBox_subset {O Z : Type*}
    [NormedAddCommGroup O] [NormedSpace ℝ O] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {d : ℕ} (k : (Fin d → ℝ) ≃L[ℝ] O) (Ω : Opens (O × Z)) (h0 : (0 : O × Z) ∈ Ω) :
    ∃ r > (0 : ℝ), ∃ (Q : Opens O) (U : Opens Z), 0 ∈ U ∧
      k ⁻¹' (Q : Set O) = openIntervalBox d (-r) r ∧ productTestDomain Q U ≤ Ω := by
  let φ : (Fin d → ℝ) × Z → O × Z := fun p ↦ (k p.1, p.2)
  have hφ : Continuous φ := (k.continuous.comp continuous_fst).prodMk continuous_snd
  have hV : IsOpen (φ ⁻¹' (Ω : Set (O × Z))) := Ω.isOpen.preimage hφ
  have hV0 : ((0 : Fin d → ℝ), (0 : Z)) ∈ φ ⁻¹' (Ω : Set (O × Z)) := by
    simpa [φ, ← Prod.zero_eq_mk] using h0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV _ hV0
  let B := openIntervalBox d (-r) r
  let Q : Opens O := ⟨k.symm ⁻¹' (B : Set (Fin d → ℝ)), B.isOpen.preimage k.symm.continuous⟩
  let U : Opens Z := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  refine ⟨r, hr, Q, U, Metric.mem_ball_self hr, ?_, ?_⟩
  · ext t
    simp [Q, B]
  · intro p hp
    have hp' := mem_productTestDomain.mp hp
    have ht : k.symm p.1 ∈ B := hp'.1
    have hnorm : k.symm p.1 ∈ Metric.ball 0 r := by
      rw [ball_pi _ hr]
      intro i _
      simpa only [Metric.mem_ball, Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using
        (mem_openIntervalBox.mp ht i)
    have h := hball (show (k.symm p.1, p.2) ∈ Metric.ball (0, 0) r by
      rw [← ball_prod_same]
      exact ⟨hnorm, hp'.2⟩)
    simpa [φ] using h

/-- At a Harish-Chandra regular point, a conjugation-invariant
distribution becomes, after division by the smooth right coordinate density,
integration in the orbit directions paired with a distribution on a neighborhood
in the centralizer parameters. -/
theorem exists_normalizedRegularConjugationFactor
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    (g : G) (hg : IsHarishChandraRegular I g)
    {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ}
    (hD : IsConjugationInvariantDistribution I D) :
    let d := Module.finrank ℝ Orbit(g)
    let k : (Fin d → ℝ) ≃L[ℝ] Orbit(g) :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
    let hcomp := isCompl_conjugationDifference_of_isHarishChandraRegular I hG μ g hg
    let ρ := conjugationSliceDensity I g hcomp
    ∃ (e : PartialDiffeomorph 𝓘(ℝ, Parameters(g)) I Parameters(g) G ∞)
      (r : ℝ) (U : Opens Slice(g)),
      let Ω := localCoordinateDomain I g e.toOpenPartialHomeomorph
      0 ∈ e.source ∧
      e.target ⊆ (extChartAt I g).source ∩ { x : G | IsHarishChandraRegular I x } ∧
      EqOn (boundarylessConjugationSlice I g) e e.source ∧ 0 < r ∧ 0 ∈ U ∧
      ∃ (hρ : ContDiffOn ℝ ∞ ρ Ω) (hpos : ∀ p ∈ Ω, 0 < ρ p)
        (J : 𝓓(productTestDomain U (openIntervalBox d (-r) r), ℝ) →L[ℝ] 𝓓(Ω, ℝ))
        (S : 𝓓'(U, ℂ)),
        (∀ f z t, J f (k t, z) = f (z, t)) ∧
        ∀ f, normalizedConjugationCoordinateDistribution I g e.toOpenPartialHomeomorph
          e.contMDiffOn_invFun hD hρ hpos (J f) = S (productFiberIntegralTest volume f) := by
  dsimp only
  obtain ⟨e, h0, htarget, hfe⟩ := exists_regularConjugationPartialDiffeomorph I hG μ g hg
  have hx : e.target ⊆ (extChartAt I g).source := htarget.trans inter_subset_left
  let φ := e.toOpenPartialHomeomorph
  let Ω := localCoordinateDomain I g φ
  have hΩ : (Ω : Set Parameters(g)) = φ.source := coe_localCoordinateDomain_eq_source I g φ hx
  have hΩmem {p : Parameters(g)} : p ∈ Ω ↔ p ∈ φ.source := Set.ext_iff.mp hΩ p
  let d := Module.finrank ℝ Orbit(g)
  let k : (Fin d → ℝ) ≃L[ℝ] Orbit(g) := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  obtain ⟨r, hr, Q, U, hUz, hQ, hU⟩ := exists_productBox_subset k Ω (hΩmem.mpr h0)
  let hcomp := isCompl_conjugationDifference_of_isHarishChandraRegular I hG μ g hg
  let L := (Langlands.LinearAlgebra.rangeKerSliceEquiv (conjugationDifference I g)
    hcomp).toContinuousLinearEquiv
  let ρ := conjugationSliceDensity I g hcomp
  have hloc := isLocalDiffeomorphOn_of_eqOn_openPartialHomeomorph I φ
    e.contMDiffOn_toFun e.contMDiffOn_invFun hfe
  have hρ : ContDiffOn ℝ ∞ ρ Ω := by
    rw [hΩ]
    exact contDiffOn_rightCoordinateDensity I L (contMDiff_boundarylessConjugationSlice I g) hloc
  have hpos (p : Parameters(g)) (hp : p ∈ Ω) : 0 < ρ p :=
    rightCoordinateDensity_pos I L (hloc ⟨p, hΩmem.mp hp⟩)
  have hdiv (X : GroupLieAlgebra I G) :
      HasZeroWeightedDivergence Ω ρ (coordinateConjugationField I φ X) := by
    have h := hasZeroWeightedDivergence_rightCoordinateDensity I φ e.contMDiffOn_toFun
      e.contMDiffOn_invFun (contMDiff_boundarylessConjugationSlice I g) hfe L
      (absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hG) X
    intro p hp
    exact h p (hΩmem.mp hp)
  let a := (subspaceParameterProduct I (G := G) (LinearMap.range (conjugationDifference I g)))
  let b (z : Slice(g)) := g * subspaceParameterProduct I (LinearMap.ker (conjugationDifference I g)) z
  have ha := contMDiff_subspaceParameterProduct I (G := G) (LinearMap.range (conjugationDifference I g))
  have hφ : EqOn φ (fun p : Parameters(g) ↦ a p.1 * b p.2 * (a p.1)⁻¹) φ.source :=
    hfe.symm
  have hrr : -r < r := by linarith
  obtain ⟨J, S, hJ, hS⟩ := exists_normalizedConjugationSliceFactor I g φ
    e.contMDiffOn_toFun e.contMDiffOn_invFun hx hD hρ hpos hdiv a ha b hφ k hrr hQ U hU
  exact ⟨e, r, U, h0, htarget, hfe, hr, hUz, hρ, hpos, J, S, hJ, hS⟩

end Langlands.Archimedean
