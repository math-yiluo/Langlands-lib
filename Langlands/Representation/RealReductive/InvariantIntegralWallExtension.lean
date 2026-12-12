import Langlands.Representation.RealReductive.RhoCoverOneSidedLimits
import Langlands.Representation.RealReductive.InvariantIntegralWallChart
import Langlands.Representation.RealReductive.InvariantIntegralExtensionStatement
import Langlands.Representation.RealReductive.InvariantIntegralJumpRelationStatement
import Langlands.Representation.RealReductive.InvariantIntegralConvergence
import Langlands.Representation.RealReductive.CartanSubgroupRegular
import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.RhoCoverCharacterDescent
import Langlands.Representation.RealReductive.CartanLengthGeometry

/-!
# Smooth extension of the invariant integral over the noncompact imaginary walls

Let `G` have connected real points, `𝔥` a θ-stable Cartan subalgebra and `P` a positive
system. Given a function `E` on the ρ-cover `H̃`, smooth on `H̃_{In-reg}` (off the walls of the
noncompact imaginary roots), its extension over the walls `wallExtension` takes at `x` the limit
of `E` from off these walls in the exponential chart at `x`. When `E` agrees with a function `F`
on the regular set, the derivatives of `E` are bounded on `H̃''`, and the derivatives of `F`
have no jumps across the walls, the extension is smooth on all of `H̃`
(`isRhoCoverSmoothOn_wallExtension`), keeps the weighted bounds of `E`
(`weightedNorm_wallExtension_le`) and is compactly supported when `F` is
(`hasCompactSupport_wallExtension`).

The theorem `invariantIntegralExtension_of_regularity_of_jumpRelation` derives the smooth
extension of Harish-Chandra's invariant integral `F_f` when the orbital integrals of `f` on the
Cartan subgroups of larger split rank vanish (`InvariantIntegralExtensionStatement`; Wallach
1988, 7.4.10, Bouaziz 1994, 3.3.1) from the regularity theorem
(`InvariantIntegralRegularityStatement`) and the jump relation across the noncompact imaginary
walls (`InvariantIntegralJumpRelationStatement`). The jump of a derivative of `F_f` across the
wall of `α` is a nonzero multiple of a derivative of the smooth extension `E'` of the invariant
integral `F_f^{H'}` of the Cayley transform `H'`, whose split rank is one larger; by the
vanishing hypothesis `F_f^{H'}` vanishes on the regular set, so `E' = 0` is admissible and the
jumps vanish.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct ContDiff Topology ENNReal
open Filter Set MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

/-! ### The zero function -/

section Zero

theorem rhoCoverExtend_zero : R.rhoCoverExtend 𝔥 P 0 = 0 := by
  funext p
  unfold rhoCoverExtend
  split_ifs <;> rfl

theorem rhoCoverDerivative_zero (Y : R.cartanZeroLieAlgebra 𝔥) :
    R.rhoCoverDerivative 𝔥 P Y 0 = 0 := by
  funext x
  simp [rhoCoverDerivative, rhoCoverExtend_zero]

theorem isRhoCoverSmoothOn_zero (U : Set (R.rhoCover 𝔥 P)) : R.IsRhoCoverSmoothOn 𝔥 P U 0 := by
  intro x _
  simp only [rhoCoverExtend_zero, Pi.zero_apply]
  exact contDiffAt_const

end Zero

/-! ### Compatible measures on a Cartan subgroup -/

/-- A Cartan subgroup carries a Haar measure, right invariant since the group is commutative, and
a compatible measure on the quotient. -/
theorem exists_isCompatible_cartanSubgroup (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ (μH : Measure (R.cartanSubgroup 𝔥)) (_ : μH.IsHaarMeasure) (_ : IsMulRightInvariant μH)
      (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH ν := by
  have hI : R.IsInnerType := connectedRealPointsInnerType _ _ R hR
  have : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  have : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  have : T2Space G := R.t2Space
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  have hHc : IsClosed ((R.cartanSubgroup 𝔥 : Subgroup R.zeroGroup) : Set R.zeroGroup) :=
    R.isClosed_cartanSubgroup 𝔥
  have : LocallyCompactSpace (R.cartanSubgroup 𝔥) := hHc.locallyCompactSpace
  have : SecondCountableTopology (R.cartanSubgroup 𝔥) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let μH : Measure (R.cartanSubgroup 𝔥) := Measure.haar
  have hcomm : ∀ x ∈ (⊤ : Subgroup (R.cartanSubgroup 𝔥)), ∀ y ∈ (⊤ : Subgroup (R.cartanSubgroup 𝔥)),
      x * y = y * x := fun x _ y _ =>
    Subtype.ext (R.commute_of_mem_cartanSubgroup hR hh.1 x.2 y.2).eq
  have : IsMulRightInvariant μH :=
    isMulRightInvariant_of_finiteIndex_of_comm ⊤ (by simp) hcomm μH
  obtain ⟨ν, hν⟩ := compatibleMeasureExists (R.cartanSubgroup 𝔥) hHc μ μH
  exact ⟨μH, inferInstance, this, ν, hν⟩

/-! ### The extension over the walls -/

section Glue

variable (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

/-- **The extension over the noncompact imaginary walls**: at `x`, the limit of
`Y ↦ E (x · exp~ Y)` at `0` from the points off the walls of the noncompact imaginary roots. -/
def wallExtension (E : R.rhoCover 𝔥 P → ℂ) (x : R.rhoCover 𝔥 P) : ℂ :=
  extendFrom (chartRegular x (R.IsNoncompactImaginaryCartanRoot 𝔥))
    (fun Y => E (x * R.rhoCoverExp hR hh hP Y)) 0

/-- The extension by limits commutes with translations. -/
theorem extendFrom_comp_add {V W : Type*} [AddGroup V] [TopologicalSpace V] [ContinuousAdd V]
    [TopologicalSpace W] (A : Set V) (f : V → W) (Y : V) :
    extendFrom ((fun Z => Y + Z) ⁻¹' A) (fun Z => f (Y + Z)) 0 = extendFrom A f Y := by
  have hmap : Filter.map (fun Z => Y + Z) (𝓝[(fun Z => Y + Z) ⁻¹' A] 0) = 𝓝[A] Y := by
    have h := (Homeomorph.addLeft Y).isEmbedding.map_nhdsWithin_eq ((fun Z => Y + Z) ⁻¹' A) 0
    have himg : (Homeomorph.addLeft Y) '' ((fun Z => Y + Z) ⁻¹' A) = A :=
      Set.image_preimage_eq A (Homeomorph.addLeft Y).surjective
    rw [himg] at h
    simpa using h
  simp only [extendFrom, limUnder]
  rw [show (fun Z => f (Y + Z)) = f ∘ (fun Z => Y + Z) from rfl, ← Filter.map_map, hmap]

include hR hh hP in
theorem chartRoot_mul_rhoCoverExp (x₀ : R.rhoCover 𝔥 P) {β : 𝔥 →ₗ[ℝ] ℂ} (hβ : β ∈ P)
    (Y Z : R.cartanZeroLieAlgebra 𝔥) :
    chartRoot (x₀ * R.rhoCoverExp hR hh hP Y) β Z = chartRoot x₀ β (Y + Z) := by
  rw [chartRoot_add, ← cartanRootCharacter_mul_rhoCoverExp_eq_chartRoot hR hh hP x₀ hβ Y]
  rfl

include hR hh hP in
theorem chartRegular_mul_rhoCoverExp (x₀ : R.rhoCover 𝔥 P) (p : (𝔥 →ₗ[ℝ] ℂ) → Prop)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    chartRegular (x₀ * R.rhoCoverExp hR hh hP Y) p = (fun Z => Y + Z) ⁻¹' chartRegular x₀ p := by
  ext Z
  exact forall₂_congr fun β hβ => by rw [chartRoot_mul_rhoCoverExp hR hh hP x₀ hβ]

/-- **The extension in a chart**: `wallExtension E (x₀ · exp~ Y)` is the extension by limits of
`Z ↦ E (x₀ · exp~ Z)` at `Y`. -/
theorem wallExtension_mul_rhoCoverExp (E : R.rhoCover 𝔥 P → ℂ) (x₀ : R.rhoCover 𝔥 P)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    wallExtension hR hh hP E (x₀ * R.rhoCoverExp hR hh hP Y) =
      extendFrom (chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥))
        (fun Z => E (x₀ * R.rhoCoverExp hR hh hP Z)) Y := by
  rw [wallExtension, chartRegular_mul_rhoCoverExp hR hh hP]
  simp only [← mul_rhoCoverExp_add hR hh hP]
  exact extendFrom_comp_add _ (fun Z => E (x₀ * R.rhoCoverExp hR hh hP Z)) Y

/-- Off the walls of the noncompact imaginary roots the extension is `E`. -/
theorem wallExtension_mul_rhoCoverExp_of_mem {E : R.rhoCover 𝔥 P → ℂ}
    (hE : R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E)
    (x₀ : R.rhoCover 𝔥 P) {Y : R.cartanZeroLieAlgebra 𝔥}
    (hY : Y ∈ chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥)) :
    wallExtension hR hh hP E (x₀ * R.rhoCoverExp hR hh hP Y) = E (x₀ * R.rhoCoverExp hR hh hP Y) := by
  rw [wallExtension_mul_rhoCoverExp]
  have hc : ContinuousAt (fun Z => E (x₀ * R.rhoCoverExp hR hh hP Z)) Y :=
    ((contDiffOn_chart hR hh hP hE x₀).contDiffAt
      ((isOpen_chartRegular x₀ _).mem_nhds hY)).continuousAt
  exact extendFrom_eq (subset_closure hY) (hc.tendsto.mono_left nhdsWithin_le_nhds)

theorem wallExtension_eq {E : R.rhoCover 𝔥 P → ℂ}
    (hE : R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E)
    {x : R.rhoCover 𝔥 P} (hx : x ∈ R.rhoCoverNoncompactRegularSet 𝔥 P) :
    wallExtension hR hh hP E x = E x := by
  have h0 : (0 : R.cartanZeroLieAlgebra 𝔥) ∈
      chartRegular x (R.IsNoncompactImaginaryCartanRoot 𝔥) := by
    refine (mul_rhoCoverExp_mem_iff hR hh hP x _ 0).1 ?_
    rw [rhoCoverExp_zero hR hh hP, mul_one]
    exact hx
  have h := wallExtension_mul_rhoCoverExp_of_mem hR hh hP hE x h0
  rwa [rhoCoverExp_zero hR hh hP, mul_one] at h

/-- The hypothesis that the derivatives of `F` have no jumps across the noncompact imaginary
walls: for every noncompact imaginary `α ∈ P` there is `T` with `α(T) = i` such that at every
point `x` on the wall of `α` and on no other wall the one-sided limits at `0` of the derivatives
`∂(u) F` along `t ↦ x · exp~(t T)` agree. -/
def HasNoWallJumps (F : R.rhoCover 𝔥 P → ℂ) : Prop :=
  ∀ α ∈ P, R.IsNoncompactImaginaryCartanRoot 𝔥 α →
    ∃ T : R.cartanZeroLieAlgebra 𝔥, (α (R.cartanZeroToCartan 𝔥 T)).im = 1 ∧
      ∀ x : R.rhoCover 𝔥 P,
        ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) = 1 →
        (∀ β ∈ P, β ≠ α → β ≠ -α →
          ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1) →
        ∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (L₁ L₂ : ℂ),
          Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P word F)
            (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T))) (𝓝[>] 0) (𝓝 L₁) →
          Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P (R.rhoCoverIteratedDerivative 𝔥 P word F)
            (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T))) (𝓝[<] 0) (𝓝 L₂) →
          L₁ = L₂

variable {E F : R.rhoCover 𝔥 P → ℂ}
  (hE : R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E)
  (hEF : ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = F x)
  (hbd : ∀ word : List (R.cartanZeroLieAlgebra 𝔥), ∃ K : ℝ,
    ∀ x ∈ R.rhoCoverImaginaryRegularSet 𝔥 P, ‖R.rhoCoverIteratedDerivative 𝔥 P word E x‖ ≤ K)
  (hjump : HasNoWallJumps F)

include hE hEF hbd hjump in
/-- The extension in the chart at `x₀` is smooth on the small ball. -/
theorem contDiffOn_wallExtension_chart (x₀ : R.rhoCover 𝔥 P) {ρ : ℝ}
    (hρ : ∀ Y ∈ Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ, ∀ β ∈ P,
      ‖rootCLM β Y‖ < 2 * Real.pi ∧ (chartRoot x₀ β 0 ≠ 1 → chartRoot x₀ β Y ≠ 1)) :
    ContDiffOn ℝ ∞ (fun Y => wallExtension hR hh hP E (x₀ * R.rhoCoverExp hR hh hP Y))
      (Metric.ball 0 ρ) := by
  have h := contDiffOn_extendFrom_chart hR hh hP hρ hE hEF hbd hjump
  rwa [← funext (wallExtension_mul_rhoCoverExp hR hh hP E x₀)] at h

include hE hEF hbd hjump in
/-- **Smoothness of the extension** on all of `H̃`. -/
theorem isRhoCoverSmoothOn_wallExtension :
    R.IsRhoCoverSmoothOn 𝔥 P Set.univ (wallExtension hR hh hP E) := by
  rw [isRhoCoverSmoothOn_iff hR hh hP]
  intro x₀ _
  obtain ⟨ρ, hρ0, hρ⟩ := exists_ball_chartRoot x₀
  exact (contDiffOn_wallExtension_chart hR hh hP hE hEF hbd hjump x₀ hρ).contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ0))

include hE hEF hbd hjump in
/-- **Weighted bounds.** The bounds `(1 + σ)^r ‖∂(u) E‖ ≤ K` on `H̃''` hold for the extension on
all of `H̃`, by continuity from the regular points. -/
theorem weightedNorm_wallExtension_le (word : List (R.cartanZeroLieAlgebra 𝔥)) {r K : ℝ}
    (hK : ∀ y ∈ R.rhoCoverImaginaryRegularSet 𝔥 P,
      (1 + R.cartanLength ((((y : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ r *
        ‖R.rhoCoverIteratedDerivative 𝔥 P word E y‖ ≤ K)
    (x : R.rhoCover 𝔥 P) :
    (1 + R.cartanLength ((((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ r *
      ‖R.rhoCoverIteratedDerivative 𝔥 P word (wallExtension hR hh hP E) x‖ ≤ K := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_ball_chartRoot x
  have hsm := contDiffOn_wallExtension_chart hR hh hP hE hEF hbd hjump x hρ
  have hlt : ((word.length : ℕ) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_lt_coe.2 (ENat.natCast_lt_top _)
  have hci : ContinuousOn (iteratedFDeriv ℝ word.length
      (fun Y => wallExtension hR hh hP E (x * R.rhoCoverExp hR hh hP Y))) (Metric.ball 0 ρ) :=
    (hsm.continuousOn_iteratedFDerivWithin hlt.le Metric.isOpen_ball.uniqueDiffOn).congr
      (fun z hz => (iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hz).symm)
  have hval : ∀ Y ∈ Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) ρ,
      R.rhoCoverIteratedDerivative 𝔥 P word (wallExtension hR hh hP E)
          (x * R.rhoCoverExp hR hh hP Y) =
        iteratedFDeriv ℝ word.length
          (fun Y => wallExtension hR hh hP E (x * R.rhoCoverExp hR hh hP Y)) Y word.get := by
    intro Y hY
    rw [rhoCoverIteratedDerivative_mul_rhoCoverExp hR hh hP,
      ← Langlands.Analysis.lineDerivWord_ofFn Metric.isOpen_ball hsm _ word.get Y hY,
      List.ofFn_get]
  have hpt : Continuous fun Y : R.cartanZeroLieAlgebra 𝔥 =>
      (((((x * R.rhoCoverExp hR hh hP Y : R.rhoCover 𝔥 P) :
        R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp (continuous_const.mul (R.continuous_rhoCoverExp hR hh hP)))))
  have hσ : Continuous fun Y : R.cartanZeroLieAlgebra 𝔥 =>
      (1 + R.cartanLength (((((x * R.rhoCoverExp hR hh hP Y : R.rhoCover 𝔥 P) :
        R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ r :=
    (continuous_const.add (R.continuous_cartanLength_of_traceForm.comp hpt)).rpow_const
      fun Y => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (R.cartanLength_nonneg _)))
  have hg : ContinuousAt (fun Y : R.cartanZeroLieAlgebra 𝔥 =>
      (1 + R.cartanLength (((((x * R.rhoCoverExp hR hh hP Y : R.rhoCover 𝔥 P) :
        R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ r *
      ‖iteratedFDeriv ℝ word.length
        (fun Y => wallExtension hR hh hP E (x * R.rhoCoverExp hR hh hP Y)) Y word.get‖) 0 :=
    hσ.continuousAt.mul ((continuous_eval_const _).continuousAt.comp
      (hci.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ0)))).norm
  have h0 := subset_closure_chartRegular hR hh hP hρ Metric.isOpen_ball subset_rfl
    (fun _ => True) (Metric.mem_ball_self hρ0)
  have key := Langlands.Analysis.le_of_mem_closure_of_forall_le h0 hg
    (continuousAt_const (y := K)) fun Y hY => ?_
  · rwa [← hval 0 (Metric.mem_ball_self hρ0), rhoCoverExp_zero hR hh hP, mul_one] at key
  · rw [← hval Y hY.1]
    have hYA : Y ∈ chartRegular x (R.IsNoncompactImaginaryCartanRoot 𝔥) :=
      chartRegular_mono x (fun _ _ => trivial) hY.2
    have heq : R.rhoCoverIteratedDerivative 𝔥 P word (wallExtension hR hh hP E)
        (x * R.rhoCoverExp hR hh hP Y) =
          R.rhoCoverIteratedDerivative 𝔥 P word E (x * R.rhoCoverExp hR hh hP Y) := by
      rw [rhoCoverIteratedDerivative_mul_rhoCoverExp hR hh hP,
        rhoCoverIteratedDerivative_mul_rhoCoverExp hR hh hP]
      refine (Langlands.Analysis.lineDerivWord_eventuallyEq _ ?_).eq_of_nhds
      filter_upwards [(isOpen_chartRegular x _).mem_nhds hYA] with Z hZ
      exact wallExtension_mul_rhoCoverExp_of_mem hR hh hP hE x hZ
    rw [heq]
    exact hK _ ((mul_rhoCoverExp_mem_iff hR hh hP x (R.IsImaginaryCartanRoot 𝔥) Y).2
      (chartRegular_mono x (fun _ _ => trivial) hY.2))

include hE hEF hbd hjump in
/-- **Compact support.** The support of the extension lies in the closed support of `F`. -/
theorem hasCompactSupport_wallExtension (hF : HasCompactSupport F) :
    HasCompactSupport (wallExtension hR hh hP E) := by
  refine hF.mono' fun x hx => ?_
  by_contra hxF
  apply hx
  have hFe := notMem_tsupport_iff_eventuallyEq.1 hxF
  obtain ⟨ρ, hρ0, hρ⟩ := exists_ball_chartRoot x
  have hsm := contDiffOn_wallExtension_chart hR hh hP hE hEF hbd hjump x hρ
  have hc : Continuous fun Y : R.cartanZeroLieAlgebra 𝔥 => x * R.rhoCoverExp hR hh hP Y :=
    continuous_const.mul (R.continuous_rhoCoverExp hR hh hP)
  have hFe' : ∀ᶠ Y in 𝓝 (0 : R.cartanZeroLieAlgebra 𝔥), F (x * R.rhoCoverExp hR hh hP Y) = 0 := by
    have ht := hc.tendsto 0
    rw [rhoCoverExp_zero hR hh hP, mul_one] at ht
    exact ht hFe
  obtain ⟨ε, hε, hεF⟩ := Metric.eventually_nhds_iff_ball.1 hFe'
  have hUρ : Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) (min ε ρ) ⊆ Metric.ball 0 ρ :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hUε : Metric.ball (0 : R.cartanZeroLieAlgebra 𝔥) (min ε ρ) ⊆ Metric.ball 0 ε :=
    Metric.ball_subset_ball (min_le_left _ _)
  have h0 := subset_closure_chartRegular hR hh hP hρ Metric.isOpen_ball hUρ (fun _ => True)
    (Metric.mem_ball_self (lt_min hε hρ0))
  have hcont : ContinuousAt
      (fun Y => ‖wallExtension hR hh hP E (x * R.rhoCoverExp hR hh hP Y)‖) 0 :=
    (hsm.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ0))).norm
  have key := Langlands.Analysis.le_of_mem_closure_of_forall_le h0 hcont
    (continuousAt_const (y := (0 : ℝ))) fun Y hY => ?_
  · rw [rhoCoverExp_zero hR hh hP, mul_one] at key
    exact norm_le_zero_iff.1 key
  · have hYA : Y ∈ chartRegular x (R.IsNoncompactImaginaryCartanRoot 𝔥) :=
      chartRegular_mono x (fun _ _ => trivial) hY.2
    have hreg : x * R.rhoCoverExp hR hh hP Y ∈ R.rhoCoverRegularSet 𝔥 P := fun β hβ =>
      (mul_rhoCoverExp_mem_iff hR hh hP x (fun _ => True) Y).2 hY.2 β hβ trivial
    rw [wallExtension_mul_rhoCoverExp_of_mem hR hh hP hE x hYA, hEF _ hreg,
      hεF Y (hUε hY.1), norm_zero]

end Glue

/-! ### The invariant integral -/

section InvariantIntegral

/-- **No jumps.** If the orbital integrals of `f` on the Cartan subgroups of larger split rank
vanish at their regular points, the jump relation gives derivatives of the invariant integral
`F_f` without jumps across the noncompact imaginary walls. -/
theorem hasNoWallJumps_invariantIntegral (hjr : InvariantIntegralJumpRelationStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure]
    [IsMulRightInvariant μH] (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν) {f : R.zeroGroup → ℂ}
    (hf : R.schwartzSpace d f)
    (hvan : ∀ 𝔥' : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥' →
      R.splitRank 𝔥 < R.splitRank 𝔥' →
      ∀ (μH' : Measure (R.cartanSubgroup 𝔥')) [μH'.IsHaarMeasure]
        [IsMulRightInvariant μH'] (ν' : Measure (LeftQuotient (R.cartanSubgroup 𝔥'))),
        IsCompatible (R.cartanSubgroup 𝔥') μ μH' ν' →
        ∀ h : R.cartanSubgroup 𝔥', R.weylDiscriminant ((h : R.zeroGroup) : G) ≠ 0 →
          cartanOrbitalIntegral 𝔥' ν' (h : R.zeroGroup) f = 0) :
    HasNoWallJumps (R.invariantIntegral 𝔥 P ν f) := by
  intro α _ hnc
  obtain ⟨⟨T, U, V, hT, hUV, hTUV⟩, hall⟩ := hjr 𝔸 G R hR 𝔥 hh α hnc
  refine ⟨T, hT, fun x hxα hxβ word L₁ L₂ h₁ h₂ => ?_⟩
  obtain ⟨𝔥', V', κ, -, -, -, hh', hrank, hP'all⟩ := hall T U V hT hUV hTUV
  obtain ⟨hx𝔥', hx'all⟩ := hP'all P hP x hxα hxβ
  obtain ⟨P', hP'⟩ := exists_isCartanPositiveSystem hh'
  obtain ⟨y, hy⟩ := R.rhoCoverProjection_surjective 𝔥' P'
    ⟨((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup), hx𝔥'⟩
  obtain ⟨-, hmeas⟩ := hx'all P' hP' y (congrArg Subtype.val hy)
  obtain ⟨μH', hHaar', hRI', ν', hc'⟩ := exists_isCompatible_cartanSubgroup hR hh' μ
  obtain ⟨c, -, hcf⟩ := hmeas d μ μH ν μH' ν' hc hc'
  have hzero : ∀ z ∈ R.rhoCoverRegularSet 𝔥' P',
      (0 : R.rhoCover 𝔥' P' → ℂ) z = R.invariantIntegral 𝔥' P' ν' f z := by
    intro z hz
    have hreg := isRegular_of_mem_rhoCoverRegularSet hR hh' hP'
      (fun β hβ => R.finrank_cartanRootSpace_eq_one hh' hβ) hz
    rw [Pi.zero_apply, invariantIntegral, hvan 𝔥' hh' (by omega) μH' ν' hc' _ hreg, mul_zero]
  obtain ⟨L₁', L₂', hL₁, hL₂, hdiff⟩ :=
    hcf f hf 0 (isRhoCoverSmoothOn_zero _) hzero word
  rw [tendsto_nhds_unique h₁ hL₁, tendsto_nhds_unique h₂ hL₂]
  rw [List.foldr_fixed', Pi.zero_apply, mul_zero, sub_eq_zero] at hdiff
  · exact hdiff
  · intro Y
    simp [rhoCoverDerivative_zero]

/-- **The smooth extension of the invariant integral** (`InvariantIntegralExtensionStatement`)
follows from the regularity theorem and the jump relation. -/
theorem invariantIntegralExtension_of_regularity_of_jumpRelation
    (hreg : InvariantIntegralRegularityStatement.{u, v})
    (hjr : InvariantIntegralJumpRelationStatement.{u, v}) :
    InvariantIntegralExtensionStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR 𝔥 hh P hP d μ _ μH _ _ ν hc f hf hvan
  obtain ⟨-, -, hbound, hcs, hextc, -, -⟩ := hreg 𝔸 G R hR 𝔥 hh P hP d μ μH ν hc
  obtain ⟨Ec, hEc, hEcF⟩ := hextc f hf
  have hEc'' : R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) Ec :=
    fun x hx => hEc x fun α hα hnc => hx α hα hnc.1
  have hK : ∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (r : ℝ), 0 ≤ r → ∃ K : ℝ,
      ∀ y ∈ R.rhoCoverImaginaryRegularSet 𝔥 P,
        (1 + R.cartanLength ((((y : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ r *
          ‖R.rhoCoverIteratedDerivative 𝔥 P word Ec y‖ ≤ K := by
    intro word r hr
    obtain ⟨C, n, left, right, s, hb⟩ := hbound word r hr
    have hle := hb f hf Ec hEc'' hEcF
    have hfin : (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i) f < ⊤ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.sum_lt_top.2 fun i _ =>
        schwartzDerivativeSeminorm_lt_top hf (left i) (right i) (s i))
    refine ⟨((C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i) f).toReal,
      fun y hy => ?_⟩
    have h1 : ENNReal.ofReal ((1 + R.cartanLength ((((y : R.cartanSubgroup 𝔥 × ℂˣ).1 :
        R.zeroGroup) : G))) ^ r * ‖R.rhoCoverIteratedDerivative 𝔥 P word Ec y‖) ≤
        R.rhoCoverSchwartzSeminorm 𝔥 P (R.rhoCoverImaginaryRegularSet 𝔥 P) word r Ec :=
      le_iSup₂ (f := fun x (_ : x ∈ R.rhoCoverImaginaryRegularSet 𝔥 P) => ENNReal.ofReal
        ((1 + R.cartanLength ((((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) : G))) ^ r *
          ‖R.rhoCoverIteratedDerivative 𝔥 P word Ec x‖)) y hy
    exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 (h1.trans hle)
  have hbd : ∀ word : List (R.cartanZeroLieAlgebra 𝔥), ∃ K : ℝ,
      ∀ y ∈ R.rhoCoverImaginaryRegularSet 𝔥 P,
        ‖R.rhoCoverIteratedDerivative 𝔥 P word Ec y‖ ≤ K := fun word => by
    obtain ⟨K, hK'⟩ := hK word 0 le_rfl
    exact ⟨K, fun y hy => by simpa using hK' y hy⟩
  have hjump := hasNoWallJumps_invariantIntegral hjr hR hh hP d μ μH ν hc hf hvan
  refine ⟨wallExtension hR hh hP Ec,
    isRhoCoverSmoothOn_wallExtension hR hh hP hEc hEcF hbd hjump, fun x hx => ?_,
    fun word r hr => ?_, fun hfc => ?_⟩
  · rw [wallExtension_eq hR hh hP hEc fun α hα _ => hx α hα]
    exact hEcF x hx
  · obtain ⟨K, hK'⟩ := hK word r hr
    exact lt_of_le_of_lt (iSup₂_le fun x _ => ENNReal.ofReal_le_ofReal
      (weightedNorm_wallExtension_le hR hh hP hEc hEcF hbd hjump word hK' x))
      ENNReal.ofReal_lt_top
  · exact hasCompactSupport_wallExtension hR hh hP hEc hEcF hbd hjump (hcs f hf hfc)

end InvariantIntegral

end Langlands.RealReductive.RealReductiveGroup
