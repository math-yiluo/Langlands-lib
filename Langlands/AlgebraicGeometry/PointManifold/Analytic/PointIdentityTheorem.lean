import Langlands.AlgebraicGeometry.PointManifold.Analytic.RegularC2Families
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Identity theorem for analytic maps into complex points of smooth schemes -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Filter Topology
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

variable {T : Over (Spec (CommRingCat.of ℂ))}

/-- A local function vanishes at every complex point outside its basic open. -/
theorem localValue_eq_zero_of_notMem_basicOpen {U : T.left.Opens} (a : Γ(T.left, U))
    {p : RationalPoint ℂ T}
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∉ T.left.basicOpen a) :
    localValue T U a p = 0 := by
  by_cases hpU : p.left (IsLocalRing.closedPoint ℂ) ∈ U
  · rw [localValue_of_mem _ hpU]
    by_contra h
    exact hp ((T.left.mem_basicOpen a _ hpU).2
      (isUnit_of_map_unit (Picard.pointEval T p) _ (Ne.isUnit h)))
  · exact localValue_of_notMem _ hpU

/-- A complex point lies in the basic open of a local function exactly when the function does
not vanish there. -/
theorem mem_basicOpen_iff_localValue_ne_zero {U : T.left.Opens} (a : Γ(T.left, U))
    (p : RationalPoint ℂ T) :
    p.left (IsLocalRing.closedPoint ℂ) ∈ T.left.basicOpen a ↔ localValue T U a p ≠ 0 :=
  ⟨localValue_ne_zero a, fun h => by_contra fun hp => h (localValue_eq_zero_of_notMem_basicOpen a hp)⟩

variable {N : ℕ} (hT : SmoothOfRelativeDimension N T.hom)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]

include hT in
/-- The points of `M` sent into a Zariski open subset form an open set. -/
theorem isOpen_setOf_closedPoint_mem {s : M → RationalPoint ℂ T} (hs : Continuous s)
    (W : T.left.Opens) : IsOpen {x | (s x).left (IsLocalRing.closedPoint ℂ) ∈ W} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact hs.continuousAt.eventually (eventually_mem_open hT W (s x) hx)

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M] in
/-- An analytic function on `M` is analytic in the coordinates of any chart. -/
theorem analyticAt_comp_extChartAt_symm [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : M → F} {x₀ : M} {z : Fin n → ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x₀).target)
    (hf : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, F) ω f ((extChartAt 𝓘(ℂ, Fin n → ℂ) x₀).symm z)) :
    AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x₀).symm) z := by
  have h1 : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (extChartAt 𝓘(ℂ, Fin n → ℂ) x₀).symm z :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
  exact (contMDiffAt_iff_contDiffAt.mp (hf.comp z h1)).analyticAt

include hT in
/-- **Identity theorem along an analytic map.** Let `s` be an analytic map from a complex
manifold to the complex points of a smooth scheme, `U` a preconnected set and `O ⊆ U` a
nonempty open set. If the closed points of `s` on `O` lie in a Zariski-closed set `Z`, then so do
the closed points of `s` on `U`. -/
theorem closedPoint_mem_of_isPreconnected {s : M → RationalPoint ℂ T}
    (hs : letI := smoothSchemePointCharts hT
      ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s)
    {U O : Set M} (hU : IsPreconnected U) (hO : IsOpen O) (hOU : O ⊆ U) (hOne : O.Nonempty)
    {Z : Set T.left} (hZ : IsClosed Z)
    (hOZ : ∀ x ∈ O, (s x).left (IsLocalRing.closedPoint ℂ) ∈ Z) :
    ∀ x ∈ U, (s x).left (IsLocalRing.closedPoint ℂ) ∈ Z := by
  let := smoothSchemePointCharts hT
  set pt : M → T.left := fun x => (s x).left (IsLocalRing.closedPoint ℂ) with hpt
  let G : Set M := {x | ∀ᶠ x' in 𝓝 x, pt x' ∈ Z}
  have hG : IsOpen G := isOpen_setOfPred_eventually_nhds
  have hOG : O ⊆ G := fun x hx => Filter.eventually_of_mem (hO.mem_nhds hx) hOZ
  have hclosed : closure G ⊆ G := by
    intro x hx
    obtain ⟨W', hW', hxW', -⟩ := exists_isAffineOpen_mem_and_subset
      (show pt x ∈ (⊤ : T.left.Opens) from trivial)
    set c := extChartAt 𝓘(ℂ, Fin n → ℂ) x with hc
    have hWnhds : {x' | pt x' ∈ W'} ∈ 𝓝 x :=
      (isOpen_setOf_closedPoint_mem hT hs.continuous W').mem_nhds hxW'
    have hΩ : c.target ∩ c.symm ⁻¹' {x' | pt x' ∈ W'} ∈ 𝓝 (c x) := by
      refine Filter.inter_mem (extChartAt_target_mem_nhds x) ?_
      refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact hWnhds
    obtain ⟨ε, hε, hBΩ⟩ := Metric.mem_nhds_iff.mp hΩ
    have hBpre : IsPreconnected (Metric.ball (c x) ε) := (convex_ball _ _).isPreconnected
    have hN : c.source ∩ c ⁻¹' Metric.ball (c x) ε ∈ 𝓝 x :=
      Filter.inter_mem (extChartAt_source_mem_nhds x)
        ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
    obtain ⟨x₁, ⟨hx₁src, hx₁B⟩, hx₁G⟩ := mem_closure_iff_nhds.mp hx _ hN
    have claim : ∀ z ∈ Metric.ball (c x) ε, pt (c.symm z) ∈ Z := by
      intro z hz
      by_contra hzZ
      have hzΩ := hBΩ hz
      obtain ⟨a, haZ, hza⟩ := hW'.exists_basicOpen_le
        (V := (⟨Zᶜ, hZ.isOpen_compl⟩ : T.left.Opens)) ⟨pt (c.symm z), hzZ⟩ hzΩ.2
      let g : (Fin n → ℂ) → ℂ := fun w => localValue T W' a (s (c.symm w))
      have hg : AnalyticOnNhd ℂ g (Metric.ball (c x) ε) := by
        intro w hw
        have hwΩ := hBΩ hw
        have hf : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) ω
            (fun x' => localValue T W' a (s x')) (c.symm w) :=
          (contMDiffAt_of_pointEval hT W' a (localValue T W' a)
            (fun p hp => localValue_of_mem a hp) _ hwΩ.2).comp _ (hs _)
        exact analyticAt_comp_extChartAt_symm hwΩ.1 hf
      have hg₁ : g =ᶠ[𝓝 (c x₁)] 0 := by
        have h1 : ∀ᶠ w in 𝓝 (c x₁), pt (c.symm w) ∈ Z := by
          have h2 : ∀ᶠ y in 𝓝 (c.symm (c x₁)), pt y ∈ Z := by
            rw [c.left_inv hx₁src]
            exact hx₁G
          exact (continuousAt_extChartAt_symm' hx₁src).eventually (p := fun y => pt y ∈ Z) h2
        filter_upwards [h1] with w hw
        exact localValue_eq_zero_of_notMem_basicOpen a fun hb => haZ hb hw
      have h0 := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hBpre hx₁B hg₁ hz
      exact localValue_ne_zero a hza h0
    filter_upwards [hN] with x' hx'
    have h := claim _ hx'.2
    rwa [c.left_inv hx'.1] at h
  obtain ⟨x₀, hx₀⟩ := hOne
  have hUG : U ⊆ G := hU.subset_of_closure_inter_subset hG ⟨x₀, hOU hx₀, hOG hx₀⟩
    (fun x hx => hclosed hx.1)
  exact fun x hx => (hUG hx).self_of_nhds

end Langlands.AlgebraicGeometry.PointManifold
