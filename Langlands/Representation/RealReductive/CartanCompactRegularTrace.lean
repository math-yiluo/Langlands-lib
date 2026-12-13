import Langlands.Representation.RealReductive.CartanExponentialRegularTrace
import Langlands.Representation.RealReductive.ConnectedLimitRegularHaar
import Langlands.Representation.RealReductive.CartanSliceUniformBound
import Langlands.Representation.RealReductive.CartanConjugateCompact
import Langlands.Representation.RealReductive.ExponentialComparison

/-! # Bounds for regular representatives over compact sets -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Langlands.Archimedean Langlands.Geometry.Manifold Langlands.Analysis
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- Near any element of a Cartan subgroup the relative logarithm takes values in
its Cartan subalgebra and tends to zero. -/
theorem eventually_cartanSubgroup_eq_mul_exp (ht : R.IsCartanSubalgebra 𝔱)
    (b : R.cartanSubgroup 𝔱) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k : R.cartanSubgroup 𝔱 in 𝓝 b, ∃ X ∈ 𝔱, ‖X‖ < r ∧ ((k : R.zeroGroup) : G) = ((b : R.zeroGroup) : G) * R.exp X := by
  obtain ⟨Y, hY, _, hfix⟩ := R.exists_regular_exp_fixedSubalgebra_eq_cartan ht
  let f (k : R.cartanSubgroup 𝔱) : G := (((b⁻¹ * k : R.cartanSubgroup 𝔱) : R.zeroGroup) : G)
  have hf : Continuous f := continuous_subtype_val.comp (continuous_subtype_val.comp
    (continuous_const.mul continuous_id))
  have hf' : Tendsto f (𝓝 b) (𝓝 1) := hf.tendsto' b 1 (by simp [f])
  have h1 : (1 : G) ∈ (R.expChart 1).source := mem_chart_source R.lieAlgebra (1 : G)
  have h0 : (0 : R.lieAlgebra) ∈ (R.expChart 1).target := by
    rw [← R.expChart_self 1]
    exact (R.expChart 1).map_source h1
  have hlog := ((R.expChart 1).continuousAt h1).tendsto.comp hf'
  rw [R.expChart_self] at hlog
  have ha : Continuous (R.adjoint (R.exp Y)) :=
    (R.adjoint (R.exp Y)).toLinearMap.continuous_of_finiteDimensional
  have ham := (ha.tendsto' 0 0 (map_zero _)).comp hlog
  filter_upwards [hf' ((R.expChart 1).open_source.mem_nhds h1),
    ham ((R.expChart 1).open_target.mem_nhds h0),
    hlog (Metric.ball_mem_nhds _ hr)] with k hk had hkr
  let X := R.expChart 1 (f k)
  have he : R.exp X = f k := by
    simpa only [X, R.expChart_symm_apply, one_mul] using (R.expChart 1).left_inv hk
  have hc : f k * R.exp Y = R.exp Y * f k := by
    have h := R.exp_adjoint_eq (f k) Y
    rw [show R.adjoint (f k) Y = Y from R.mem_cartanSubgroup.mp (b⁻¹ * k).property Y hY] at h
    exact mul_inv_eq_iff_eq_mul.mp h.symm
  refine ⟨X, ?_, mem_ball_zero_iff.mp hkr, ?_⟩
  · rw [← hfix, R.mem_fixedSubalgebra]
    apply (R.expChart 1).symm.injOn had ((R.expChart 1).map_source hk)
    change (R.expChart 1).symm (R.adjoint (R.exp Y) X) = (R.expChart 1).symm X
    rw [R.expChart_symm_apply, R.expChart_symm_apply, R.exp_adjoint_eq, he, ← hc,
      mul_inv_cancel_right]
  · rw [he]
    exact (mul_inv_cancel_left _ _).symm

variable [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]

set_option maxHeartbeats 1400000 in
/-- The exponential bound yields a bound near any point of a Cartan subgroup. -/
theorem exists_bound_near_cartanSubgroup (ht : R.IsCartanSubalgebra 𝔱)
    (b : R.cartanSubgroup 𝔱) {θ : G → ℂ}
    (hloc : HasLocalCartanExponentialBound (E := R.lieAlgebra) θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k : R.cartanSubgroup 𝔱 in 𝓝 b,
      let g := ((k : R.zeroGroup) : G)
      R.IsRegular g → Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ M := by
  let := R.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hR := R.isInnerType_of_connectedSpace
  have hclass := R.isHarishChandraClass hR
  obtain ⟨Y, _, hY, hfix⟩ := R.exists_regular_exp_fixedSubalgebra_eq_cartan ht
  have hreg := R.isHarishChandraRegular_of_isRegular hR hY
  let C := realAdjointFixedSubalgebra I (R.exp Y)
  have hC (X : R.lieAlgebra) : R.expChartLieEquiv X ∈ C ↔ X ∈ 𝔱 := by
    rw [← hfix, R.mem_fixedSubalgebra]
    change groupTangentConjugation I (R.exp Y) X - R.expChartLieEquiv X = 0 ↔ _
    rw [sub_eq_zero]
    exact ⟨fun h => (R.groupTangentConjugation_eq_adjoint (R.exp Y) X).symm.trans h,
      fun h => (R.groupTangentConjugation_eq_adjoint (R.exp Y) X).trans h⟩
  let a := ((b : R.zeroGroup) : G)
  have hb : C ≤ realAdjointFixedSubalgebra I a := by
    intro X hX
    change groupTangentConjugation I a (X : R.lieAlgebra) - (X : R.lieAlgebra) = 0
    exact sub_eq_zero.mpr ((R.groupTangentConjugation_eq_adjoint a X).trans
      (R.mem_cartanSubgroup.mp b.property X ((hC X).mp hX)))
  obtain ⟨M, hM, hm⟩ := hloc C a hb
    (realAdjointFixedSubalgebra_cartan_of_isHarishChandraRegular I hclass Measure.haar hreg).1
    (finrank_realAdjointFixedSubalgebra_of_isHarishChandraRegular I hclass Measure.haar hreg)
  let S : Submodule ℝ R.lieAlgebra := C.toSubmodule
  obtain ⟨r, hr, hball⟩ := (Metric.mem_nhds_iff (x := (0 : S))).mp hm
  refine ⟨M, hM, ?_⟩
  filter_upwards [R.eventually_cartanSubgroup_eq_mul_exp ht b hr] with k hk
  obtain ⟨X, hX, hXr, he⟩ := hk
  dsimp only
  rw [he]
  intro hg
  have hg' := R.isHarishChandraRegular_of_isRegular hR hg
  let x : S := ⟨X, (hC X).mpr hX⟩
  have h := hball (show x ∈ Metric.ball 0 r from mem_ball_zero_iff.mpr hXr)
  have hex : cartanExponentialParam C x = R.exp X := R.boundarylessExponential_eq_exp X
  rw [R.weylDiscriminant_eq_shiftedCoeff_of_regular hg']
  rw [← hex] at hg' ⊢
  exact h hg'

/-- On a given θ-stable Cartan, the regular points conjugate into a fixed
compact set have bounded Weyl numerator. -/
theorem exists_bound_cartanSubgroup_conj_mem (ht : R.IsThetaStableCartan 𝔱)
    {θ : G → ℂ} (hloc : HasLocalCartanExponentialBound (E := R.lieAlgebra) θ)
    {K : Set G} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (k : R.cartanSubgroup 𝔱) (y : G),
      let g := ((k : R.zeroGroup) : G)
      y⁻¹ * g * y ∈ K → R.IsRegular g → Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ M := by
  obtain ⟨S, hS, hmem⟩ := R.exists_isCompact_cartanSubgroup_of_conj_mem
    R.isInnerType_of_connectedSpace ht hK
  let P (s : Set (R.cartanSubgroup 𝔱)) := ∃ M : ℝ, 0 ≤ M ∧ ∀ k ∈ s,
    let g := ((k : R.zeroGroup) : G)
    R.IsRegular g → Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ M
  have h : P S := by
    refine hS.induction_on (p := P) ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨M, hM, hb⟩
      exact ⟨M, hM, fun k hk => hb k (hst hk)⟩
    · rintro s t ⟨M, hM, hs⟩ ⟨N, _, ht'⟩
      refine ⟨max M N, hM.trans (le_max_left _ _), ?_⟩
      rintro k (hk | hk) g hg
      · exact (hs k hk hg).trans (le_max_left _ _)
      · exact (ht' k hk hg).trans (le_max_right _ _)
    · intro k _
      obtain ⟨M, hM, hm⟩ := R.exists_bound_near_cartanSubgroup ht.1 k hloc
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hm, M, hM, fun _ h => h⟩
  obtain ⟨M, hM, hm⟩ := h
  exact ⟨M, hM, fun k y hk => hm k (hmem k y hk)⟩

/-- A conjugation-invariant function on the regular set satisfying the toral slice
bounds has bounded Weyl numerator on the regular part of every compact set. -/
theorem exists_bound_on_compact_of_cartanExponential (h₀ : R.zeroGroup = ⊤)
    {θ : G → ℂ} (hloc : HasLocalCartanExponentialBound (E := R.lieAlgebra) θ)
    (hconj : ∀ x g, R.IsRegular g → R.IsRegular (x * g * x⁻¹) → θ (x * g * x⁻¹) = θ g)
    {K : Set G} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ K, R.IsRegular g →
      Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ M := by
  obtain ⟨s, _, _, hs, hcov⟩ := R.exists_finset_regularCartanPart R.isInnerType_of_connectedSpace h₀
  choose c hc hbound using fun i : s =>
    R.exists_bound_cartanSubgroup_conj_mem (hs i i.property) hloc hK
  refine ⟨∑ i, c i, Finset.sum_nonneg fun i _ => hc i, fun g hg hreg => ?_⟩
  obtain ⟨𝔱, ht, x, hx, _⟩ := hcov g hreg
  let i : s := ⟨𝔱, ht⟩
  let k : R.cartanSubgroup 𝔱 := ⟨⟨x * g * x⁻¹, h₀.symm ▸ Subgroup.mem_top _⟩, hx.1⟩
  have hk : x⁻¹ * (x * g * x⁻¹) * x ∈ K := by
    rw [← mul_assoc x⁻¹, inv_mul_cancel_left, inv_mul_cancel_right]
    exact hg
  have h : Real.sqrt |R.weylDiscriminant (x * g * x⁻¹)| * ‖θ (x * g * x⁻¹)‖ ≤ c i :=
    hbound i k x hk hx.2
  rw [R.weylDiscriminant_conjugate, hconj x g hreg hx.2] at h
  exact h.trans (Finset.single_le_sum (f := c) (fun j _ => hc j) (Finset.mem_univ i))

/-- Compact-set Weyl bound for an invariant eigendistribution, before extension
of its smooth representative through the singular set. -/
theorem exists_bound_on_compact_of_eigendistribution (h₀ : R.zeroGroup = ⊤)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {D : Test →ₗ[ℂ] ℂ} (hD : IsHarishChandraInvariantEigendistribution I D)
    {θ : G → ℂ} (hθ : IsSmoothHaarRepresentativeOn I μ D Reg θ)
    {K : Set G} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ K, IsHarishChandraRegular I g →
      Real.sqrt |(shiftedAdjointCharpoly I g).coeff (adjointGeneralizedFixedDimension I g)| *
        ‖θ g‖ ≤ M := by
  have hR := R.isInnerType_of_connectedSpace
  have hclass := R.isHarishChandraClass hR
  have hloc := hθ.hasLocalCartanExponentialBound μ hclass hD
  obtain ⟨M, hM, hm⟩ := R.exists_bound_on_compact_of_cartanExponential h₀ hloc
    (fun x g hg hx => hθ.conjugation_eq_on_regular μ hclass hD.1 g x
      (R.isHarishChandraRegular_of_isRegular hR hg) (R.isHarishChandraRegular_of_isRegular hR hx)) hK
  refine ⟨M, hM, fun g hg hreg => ?_⟩
  rw [← R.weylDiscriminant_eq_shiftedCoeff_of_regular hreg]
  apply hm g hg
  change g ∈ R.regularSet
  rw [R.regularSet_eq_harishChandraRegular]
  exact hreg

/-- Around each point of the group, the Weyl numerator on the regular part of
a neighborhood is bounded by a constant depending on the point. -/
def HasLocallyBoundedWeylNumerator (θ : G → ℂ) : Prop :=
  ∀ a : G, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ g in 𝓝 a, IsHarishChandraRegular I g →
    Real.sqrt |(shiftedAdjointCharpoly I g).coeff (adjointGeneralizedFixedDimension I g)| *
      ‖θ g‖ ≤ M

/-- Neighborhood version of the compact-set bound, including singular base points. -/
theorem hasLocallyBoundedWeylNumerator_of_eigendistribution (h₀ : R.zeroGroup = ⊤)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {D : Test →ₗ[ℂ] ℂ} (hD : IsHarishChandraInvariantEigendistribution I D)
    {θ : G → ℂ} (hθ : IsSmoothHaarRepresentativeOn I μ D Reg θ) :
    R.HasLocallyBoundedWeylNumerator θ := by
  let := R.locallyCompactSpace
  intro a
  obtain ⟨K, hK, hKa⟩ := exists_compact_mem_nhds a
  obtain ⟨M, hM, hm⟩ := R.exists_bound_on_compact_of_eigendistribution h₀ μ hD hθ hK
  exact ⟨M, hM, eventually_of_mem hKa hm⟩

end Langlands.RealReductive.RealReductiveGroup
