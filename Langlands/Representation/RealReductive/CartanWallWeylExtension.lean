import Langlands.Representation.RealReductive.RealCartanWallHalfDensity
import Langlands.Representation.RealReductive.FullSliceCharacterAnalyticSpace

/-! # Smooth Weyl-weighted character values on one side of a Cartan wall -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Algebra.HarishChandra Langlands.Archimedean Langlands.LinearLieGroup
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

/-- The absolute Weyl factor gives a normalization independent of Cartan bases. -/
def weylWeightedValue (θ : G → ℂ) (g : G) : ℂ := Real.sqrt |R.weylDiscriminant g| * θ g

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Z : Type*} [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "H" => R.cartanSliceSubalgebra 𝔱

open private connected_half_ball from Langlands.Representation.RealReductive.RealCartanWallHalfDensity

omit [FiniteDimensional ℝ Z] in
theorem exists_denominator_factor_on_positive_ray (h₀ : R.zeroGroup = ⊤)
    (ht : R.IsThetaStableCartan 𝔱) {X : H} (B : SortedWeightBasis H X) (C : WeightBasis H)
    (b : R.cartanSubgroup 𝔱) {y : Z × ℝ → 𝔱} (hy : Continuous y)
    (hr : ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 → R.IsRegular ((b : G) * R.cartanSlice 𝔱 (y p))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 →
      R.cartanSliceDenominator B C b (y p) =
        c * Real.sqrt |R.weylDiscriminant ((b : G) * R.cartanSlice 𝔱 (y p))| := by
  let g (p : Z × ℝ) := (b : G) * R.cartanSlice 𝔱 (y p)
  have hg : Continuous g := continuous_const.mul (R.continuous_exp.comp
    (continuous_subtype_val.comp hy))
  have hσ := (R.continuous_weylDiscriminant.comp hg).abs.sqrt
  obtain ⟨r, hr', hb⟩ := Metric.mem_nhds_iff.mp hr
  obtain ⟨c,hc,he⟩ := R.cartanSliceDenominator_eq_const_mul B C b h₀ ht
    (connected_half_ball (E := Z) hr') hy.continuousOn hσ.continuousOn
    (fun p hp => (Real.sqrt_pos.mpr (abs_pos.mpr (hb hp.1 hp.2))).ne')
    (fun p _ => (Real.sq_sqrt (abs_nonneg (R.weylDiscriminant (g p)))).symm)
  refine ⟨c,hc,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Z × ℝ) hr'] with p hp h
  exact he p ⟨hp,h⟩

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {π : HilbertRepresentation.{v,w} G} {Θ : R.zeroGroup → ℂ}

set_option maxHeartbeats 1600000 in
/-- Translate the numerator to a regular point inside a half-ball, then use
regular segments from that point to extend to the closed side of the wall. -/
theorem exists_smooth_weylWeightedValue_of_unitary (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (hirr : π.IsIrreducible) (hu : π.IsUnitary) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (ht : R.IsThetaStableCartan 𝔱) (b : R.cartanSubgroup 𝔱) (y : Z × ℝ →ₗ[ℝ] 𝔱)
    (hr : ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 → R.IsRegular ((b : G) * R.cartanSlice 𝔱 (y p))) :
    ∃ F : Z × ℝ → ℂ, ContDiff ℝ ∞ F ∧ ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 →
      R.weylWeightedValue (Θ ∘ (R.fullSliceEquiv h₀).symm) ((b : G) * R.cartanSlice 𝔱 (y p)) = F p := by
  obtain ⟨r,hr',hb⟩ := Metric.mem_nhds_iff.mp hr
  let U := Metric.ball (0 : Z × ℝ) r ∩ {p | 0 < p.2}
  have hc : Convex ℝ U := (convex_ball _ _).inter
    (convex_halfSpace_gt (LinearMap.snd ℝ Z ℝ).isLinear (0 : ℝ))
  obtain ⟨a,ha⟩ := (connected_half_ball (E := Z) hr').nonempty
  let g := (b : G) * R.cartanSlice 𝔱 (y a)
  have hf := R.adjoint_mul_cartanSlice_fixes ht.1 (R.mem_cartanSubgroup.mp b.property) (y a)
  let b' : R.cartanSubgroup 𝔱 := ⟨⟨g, by rw [h₀]; trivial⟩, R.mem_cartanSubgroup.mpr hf⟩
  let x (p : Z × ℝ) := y p - y a
  have hx : ContDiff ℝ ∞ x := y.toContinuousLinearMap.contDiff.sub contDiff_const
  have he (p : Z × ℝ) : g * R.cartanSlice 𝔱 (x p) = (b : G) * R.cartanSlice 𝔱 (y p) := by
    unfold g x
    rw [mul_assoc, ← R.cartanSlice_add 𝔱 ht.1, add_sub_cancel]
  have hs := R.isSplitCartan_cartanSliceSubalgebra 𝔱 ht.1
  obtain ⟨C⟩ := hs.nonempty_weightBasis
  obtain ⟨X,hX⟩ := C.exists_isRealRegular
  obtain ⟨B⟩ := hs.nonempty_sortedWeightBasis hX
  obtain ⟨S,_,han,hexp⟩ := R.exists_analyticSpace_fullSliceCharacter hI h₀ hirr hu hΘ ht.1 hX B C
  obtain ⟨f,hf',hval⟩ := hexp g hf (hb ha.1 ha.2)
  obtain ⟨c,hc',he'⟩ := R.exists_denominator_factor_on_positive_ray h₀ ht B C b' hx.continuous
    (hr.mono fun p hp ht' => show R.IsRegular (g * R.cartanSlice 𝔱 (x p)) by rw [he]; exact hp ht')
  have hsm : ContDiff ℝ ∞ f := (han f hf').contDiff
  refine ⟨fun p => c⁻¹ * f (x p), contDiff_const.mul (hsm.comp hx), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Z × ℝ) hr', he'] with p hp hd hpos
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, R.IsRegular (g * R.cartanSlice 𝔱 (t • x p)) := by
    intro t ht'
    let q := (1-t) • a + t • p
    have hq : q ∈ U := hc ha ⟨hp,hpos⟩ (sub_nonneg.mpr ht'.2) ht'.1 (sub_add_cancel _ _)
    have heq : t • x p = x q := by
      simp only [x,q,map_add,map_smul,sub_smul,one_smul,smul_sub,map_sub]
      abel
    rw [heq, he]
    exact hb hq.1 hq.2
  rw [hval _ hseg, ← he]
  change _ = c⁻¹ * (R.cartanSliceDenominator B C b' (x p) * _)
  rw [hd hpos, mul_assoc c, inv_mul_cancel_left₀ hc']
  rfl

end Langlands.RealReductive.RealReductiveGroup
