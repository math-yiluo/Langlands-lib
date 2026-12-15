import Langlands.Representation.RealReductive.UnitaryWeylWallMatching
import Langlands.Representation.RealReductive.InducedCharacterGrowth

/-! # Wall matching of finite tempered character sums and differences -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open Langlands.HarmonicAnalysis Filter Set MeasureTheory
open scoped _root_.Topology
open RealCartanRootTriple
open private ray_differentiable from Langlands.Representation.RealReductive.UnitaryWeylWallMatching

section Rays
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f n F N : E × ℝ → ℂ}

private theorem ray_derivative_congr (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N)
    (h : ∀ᶠ p in 𝓝 (0 : E × ℝ), 0 < p.2 → F p = N p) :
    ∀ᶠ z in 𝓝 (0 : E), rankOneWallDerivative F z = rankOneWallDerivative N z := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (show {p | 0 < p.2 → F p = N p} ∈
    𝓝 ((0 : E),(0 : ℝ)) from h)
  filter_upwards [hU] with z hz
  have hc (g : E × ℝ → ℂ) (hg : ContDiff ℝ ∞ g) : Continuous (deriv fun t => g (z,t)) :=
    (hg.comp (contDiff_const.prodMk contDiff_id)).continuous_deriv (by simp)
  refine tendsto_nhds_unique_of_eventuallyEq ((hc F hF).continuousWithinAt (s := Ioi (0 : ℝ))
    (x := 0)) ((hc N hN).continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr hV),
    self_mem_nhdsWithin] with t ht ht'
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [ht, isOpen_Ioi.mem_nhds ht'] with r hr hr'
  exact hUV (show (z,r) ∈ U ×ˢ V from ⟨hz,hr⟩) hr'

theorem HasMatchingRayValues.derivative_eq (h : HasMatchingRayValues f n)
    (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N)
    (hf : ∀ᶠ p in 𝓝 (0 : E × ℝ), 0 < p.2 → f p = F p)
    (hn : ∀ᶠ p in 𝓝 (0 : E × ℝ), 0 < p.2 → n p = N p) :
    ∀ᶠ z in 𝓝 (0 : E), rankOneWallDerivative F z = rankOneWallDerivative N z := by
  obtain ⟨A,B,hA,hB,ha,hb,hm⟩ := h
  have h₁ := ray_derivative_congr hF hA ((hf.and ha).mono fun _ hp ht => (hp.1 ht).symm.trans (hp.2 ht))
  have h₂ := ray_derivative_congr hN hB ((hn.and hb).mono fun _ hp ht => (hp.1 ht).symm.trans (hp.2 ht))
  filter_upwards [h₁,h₂,hm] with z hz hz' hm'
  exact hz.trans (hm'.trans hz'.symm)

end Rays
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

/-- The absolute Weyl numerator matches across every rank-one wall of each
θ-stable Cartan, with the same positive normal parameter on the two sides. -/
def HasWeylWallMatching (θ : G → ℂ) : Prop :=
  ∀ ⦃h : LieSubalgebra ℝ R.lieAlgebra⦄ ⦃α : h →ₗ[ℝ] ℂ⦄ (P : R.RealCartanRootTriple h α)
    (hh : R.IsThetaStableCartan h), R.IsRealCartanRoot h α →
      ∀ {b : R.cartanSubgroup h}, IsRankOneCartanWall α b → P.HasWeylWallMatching hh b θ

variable {R} {θ ψ : G → ℂ}

theorem HasWeylWallMatching.sub (hθ : R.HasWeylWallMatching θ) (hψ : R.HasWeylWallMatching ψ) :
    R.HasWeylWallMatching (θ - ψ) := by
  intro h α P hh hα b hb
  obtain ⟨F,N,hF,hN,hf,hn,hm⟩ := hθ P hh hα hb
  obtain ⟨A,B,hA,hB,ha,hb',hm'⟩ := hψ P hh hα hb
  refine ⟨fun p => F p - A p, fun p => N p - B p, hF.sub hA, hN.sub hB, ?_, ?_, ?_⟩
  · filter_upwards [hf,ha] with p hf' ha' ht
    rw [← hf' ht, ← ha' ht, weylWeightedValue, Pi.sub_apply, mul_sub]
    rfl
  · filter_upwards [hn,hb'] with p hn' hb'' ht
    rw [← hn' ht, ← hb'' ht, weylWeightedValue, Pi.sub_apply, mul_sub]
    rfl
  filter_upwards [hm,hm'] with z hz hz'
  unfold rankOneWallDerivative at hz hz' ⊢
  rw [deriv_fun_sub (ray_differentiable hF z) (ray_differentiable hA z),
      deriv_fun_sub (ray_differentiable hN z) (ray_differentiable hB z), hz, hz']

set_option maxHeartbeats 1200000 in
theorem hasWeylWallMatching_of_eq_sum (h₀ : R.zeroGroup = ⊤) {J : Type*} [Fintype J]
    (φ : J → G → ℂ) (hφ : ∀ j, R.HasWeylWallMatching (φ j))
    (he : ∀ g, R.IsRegular g → θ g = ∑ j, φ j g) : R.HasWeylWallMatching θ := by
  intro h α P hh hα b hb
  have hm (j : J) := hφ j P hh hα hb
  unfold RealCartanRootTriple.HasWeylWallMatching HasMatchingRayValues at hm
  choose F N hF hN hf hn hd using hm
  have ht := P.isThetaStableCartan_inverseCayleyCartan hh
  have hsr := (P.isCartanWallChart_split hα hb).regular h₀ hh
  have hkr := (P.isCartanWallChart_compact hh hα hb (b' := P.compactWallPoint hh hα hb) rfl).regular h₀ ht
  refine ⟨fun p => ∑ j, F j p, fun p => ∑ j, N j p,
    ContDiff.sum (fun j _ => hF j), ContDiff.sum (fun j _ => hN j), ?_, ?_, ?_⟩
  · filter_upwards [hsr, eventually_all.mpr hf] with p hr hp hpos
    erw [weylWeightedValue, he _ (hr hpos.ne'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hp j hpos
  · filter_upwards [hkr, eventually_all.mpr hn] with p hr hp hpos
    erw [weylWeightedValue, he _ (hr hpos.ne'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hp j hpos
  filter_upwards [eventually_all.mpr hd] with z hz
  have hs (g : J → rankOneRootKernel α × ℝ → ℂ) (hg : ∀ j, ContDiff ℝ ∞ (g j)) :
      rankOneWallDerivative (fun p => ∑ j, g j p) z = ∑ j, rankOneWallDerivative (g j) z := by
    unfold rankOneWallDerivative
    exact (HasDerivAt.fun_sum (fun j _ => (ray_differentiable (hg j) z).hasDerivAt)).deriv
  rw [hs F hF, hs N hN]
  exact Finset.sum_congr rfl fun j _ => hz j

variable [T2Space G] [ConnectedSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {Θ : R.zeroGroup → ℂ}

theorem hasWeylWallMatching_of_unitary (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {π : HilbertRepresentation G} (hirr : π.IsIrreducible) (hu : π.IsUnitary)
    (hΘ : IsRegularCharacterFunction π 1 μ Θ) :
    R.HasWeylWallMatching (Θ ∘ (R.fullSliceEquiv h₀).symm) := by
  intro h α P hh hα b hb
  exact P.hasWeylWallMatching_of_unitary hh hα hb h₀ hs hirr hu hΘ

theorem IsFiniteTemperedCharacterSum.hasWeylWallMatching (h : R.IsFiniteTemperedCharacterSum μ Θ)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥) :
    R.HasWeylWallMatching (Θ ∘ (R.fullSliceEquiv h₀).symm) := by
  obtain ⟨n,τ,θ,ht,he⟩ := h
  refine hasWeylWallMatching_of_eq_sum h₀ (fun j => θ j ∘ (R.fullSliceEquiv h₀).symm) ?_
    (fun g hg => he _ hg)
  intro j
  have hu : (τ j).IsUnitary := fun g => (ht j).2.1.1 ⟨g, by rw [h₀]; trivial⟩
  exact hasWeylWallMatching_of_unitary h₀ hs (ht j).1 hu (ht j).2.2

end Langlands.RealReductive.RealReductiveGroup
