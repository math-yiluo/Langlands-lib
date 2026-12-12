import Langlands.Representation.RealReductive.InvariantIntegralWallExtension

/-!
# Smooth extension of a function on the ρ-cover from local models

Let `G` have connected real points, `𝔥` a θ-stable Cartan subalgebra and `P` a positive
system. For a function `F` on the ρ-cover `H̃`, `regularExtension F` takes at `x` the limit at
`0` of `Y ↦ F(x · exp~ Y)` from the regular points of the exponential chart at `x`.

Suppose that at every point `x₀` of a set `U` containing the regular set there is an open
neighbourhood `Ω` of `0` and a function `g` smooth on `Ω` with `F(x₀ · exp~ Y) = g(Y)` at the
`Y ∈ Ω` where `x₀ · exp~ Y` is regular. Since the regular points are dense in the chart,
`regularExtension F (x₀ · exp~ Y) = g(Y)` near `0`; hence `regularExtension F` is smooth on `U`
and agrees with `F` on the regular set (`regularExtension_of_localModel`).
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Topology
open Filter Set

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
  (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

/-- **The extension from the regular points**: at `x`, the limit of `Y ↦ F (x · exp~ Y)` at `0`
from the regular points of the chart. -/
def regularExtension (F : R.rhoCover 𝔥 P → ℂ) (x : R.rhoCover 𝔥 P) : ℂ :=
  extendFrom (chartRegular x (fun _ => True)) (fun Y => F (x * R.rhoCoverExp hR hh hP Y)) 0

theorem regularExtension_mul_rhoCoverExp (F : R.rhoCover 𝔥 P → ℂ) (x₀ : R.rhoCover 𝔥 P)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    regularExtension hR hh hP F (x₀ * R.rhoCoverExp hR hh hP Y) =
      extendFrom (chartRegular x₀ (fun _ => True))
        (fun Z => F (x₀ * R.rhoCoverExp hR hh hP Z)) Y := by
  rw [regularExtension, chartRegular_mul_rhoCoverExp hR hh hP]
  simp only [← mul_rhoCoverExp_add hR hh hP]
  exact extendFrom_comp_add _ (fun Z => F (x₀ * R.rhoCoverExp hR hh hP Z)) Y

include hR hh hP in
theorem mul_rhoCoverExp_mem_regularSet_iff (x₀ : R.rhoCover 𝔥 P)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    x₀ * R.rhoCoverExp hR hh hP Y ∈ R.rhoCoverRegularSet 𝔥 P ↔
      Y ∈ chartRegular x₀ (fun _ => True) := by
  rw [← mul_rhoCoverExp_mem_iff hR hh hP x₀ _ Y]
  exact forall₂_congr fun _ _ => by simp

include hR hh hP in
/-- **Smoothness from local models.** If at every point `x₀` of `U ⊇ H̃'` the function
`Y ↦ F (x₀ · exp~ Y)` agrees at the regular points of an open neighbourhood `Ω` of `0` with a
function smooth on `Ω`, then the extension of `F` from the regular points is smooth on `U` and
agrees with `F` on the regular set. -/
theorem regularExtension_of_localModel {F : R.rhoCover 𝔥 P → ℂ} {U : Set (R.rhoCover 𝔥 P)}
    (hU : R.rhoCoverRegularSet 𝔥 P ⊆ U)
    (hloc : ∀ x₀ ∈ U, ∃ Ω : Set (R.cartanZeroLieAlgebra 𝔥), IsOpen Ω ∧ (0 : _) ∈ Ω ∧
      ∃ g : R.cartanZeroLieAlgebra 𝔥 → ℂ, ContDiffOn ℝ ∞ g Ω ∧
        ∀ Y ∈ Ω, x₀ * R.rhoCoverExp hR hh hP Y ∈ R.rhoCoverRegularSet 𝔥 P →
          F (x₀ * R.rhoCoverExp hR hh hP Y) = g Y) :
    R.IsRhoCoverSmoothOn 𝔥 P U (regularExtension hR hh hP F) ∧
      ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, regularExtension hR hh hP F x = F x := by
  have key : ∀ x₀ ∈ U, ∃ Ω : Set (R.cartanZeroLieAlgebra 𝔥), IsOpen Ω ∧ (0 : _) ∈ Ω ∧
      ∃ g : R.cartanZeroLieAlgebra 𝔥 → ℂ, ContDiffOn ℝ ∞ g Ω ∧
        (∀ Y ∈ Ω, regularExtension hR hh hP F (x₀ * R.rhoCoverExp hR hh hP Y) = g Y) ∧
        ∀ Y ∈ Ω, x₀ * R.rhoCoverExp hR hh hP Y ∈ R.rhoCoverRegularSet 𝔥 P →
          F (x₀ * R.rhoCoverExp hR hh hP Y) = g Y := by
    intro x₀ hx₀
    obtain ⟨Ω, hΩ, h0, g, hg, hFg⟩ := hloc x₀ hx₀
    obtain ⟨ρ, hρ0, hρ⟩ := exists_ball_chartRoot x₀
    have hΩ' : IsOpen (Ω ∩ Metric.ball 0 ρ) := hΩ.inter Metric.isOpen_ball
    refine ⟨Ω ∩ Metric.ball 0 ρ, hΩ', ⟨h0, Metric.mem_ball_self hρ0⟩, g,
      hg.mono inter_subset_left, fun Y hY => ?_, fun Y hY => hFg Y hY.1⟩
    rw [regularExtension_mul_rhoCoverExp]
    have hcl := subset_closure_chartRegular hR hh hP hρ hΩ' inter_subset_right
      (fun _ => True) hY
    apply extendFrom_eq (closure_mono inter_subset_right hcl)
    have hgc : ContinuousAt g Y := hg.continuousOn.continuousAt (hΩ.mem_nhds hY.1)
    refine (hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [inter_mem_nhdsWithin (chartRegular x₀ (fun _ => True))
      (hΩ.mem_nhds hY.1)] with Z hZ
    exact (hFg Z hZ.2 ((mul_rhoCoverExp_mem_regularSet_iff hR hh hP x₀ Z).2 hZ.1)).symm
  constructor
  · rw [isRhoCoverSmoothOn_iff hR hh hP]
    intro x₀ hx₀
    obtain ⟨Ω, hΩ, h0, g, hg, hE, -⟩ := key x₀ hx₀
    exact (hg.contDiffAt (hΩ.mem_nhds h0)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ.mem_nhds h0) hE)
  · intro x hx
    obtain ⟨Ω, hΩ, h0, g, hg, hE, hF⟩ := key x (hU hx)
    have h1 := hE 0 h0
    have h2 := hF 0 h0 (by rwa [rhoCoverExp_zero hR hh hP, mul_one])
    rw [rhoCoverExp_zero hR hh hP, mul_one] at h1 h2
    rw [h1, h2]

include hR hh hP in
/-- **Joint smoothness in charts.** If a family `E y a` is jointly smooth at `(0, a₀)` in the
exponential chart at every point of `U` and every `a₀`, then `(Y, a) ↦ E (x · exp~ Y) a` is
smooth at `(Y₀, a₀)` whenever `x · exp~ Y₀ ∈ U`. -/
theorem contDiffAt_mul_rhoCoverExp_prod {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set (R.rhoCover 𝔥 P)} {E : R.rhoCover 𝔥 P → V → ℂ}
    (hE : ∀ y ∈ U, ∀ a₀ : V, ContDiffAt ℝ ∞ (fun p : R.cartanZeroLieAlgebra 𝔥 × V =>
      R.rhoCoverExtend 𝔥 P (fun y => E y p.2)
        (R.rhoCoverCurve 𝔥 P (y : R.cartanSubgroup 𝔥 × ℂˣ) p.1)) (0, a₀))
    (x : R.rhoCover 𝔥 P) {Y₀ : R.cartanZeroLieAlgebra 𝔥}
    (hY₀ : x * R.rhoCoverExp hR hh hP Y₀ ∈ U) (a₀ : V) :
    ContDiffAt ℝ ∞ (fun p : R.cartanZeroLieAlgebra 𝔥 × V =>
      E (x * R.rhoCoverExp hR hh hP p.1) p.2) (Y₀, a₀) := by
  have h1 := hE _ hY₀ a₀
  simp only [rhoCoverExtend_rhoCoverCurve hR hh hP] at h1
  have heq : (fun p : R.cartanZeroLieAlgebra 𝔥 × V => E (x * R.rhoCoverExp hR hh hP p.1) p.2) =
      (fun p : R.cartanZeroLieAlgebra 𝔥 × V =>
        E (x * R.rhoCoverExp hR hh hP Y₀ * R.rhoCoverExp hR hh hP p.1) p.2) ∘
        (fun p : R.cartanZeroLieAlgebra 𝔥 × V => (p.1 - Y₀, p.2)) := by
    funext p
    simp only [Function.comp_apply, ← mul_rhoCoverExp_add hR hh hP, add_sub_cancel]
  rw [heq]
  refine ContDiffAt.comp (Y₀, a₀) (by simpa using h1) ?_
  exact ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd)

end Langlands.RealReductive.RealReductiveGroup

end
