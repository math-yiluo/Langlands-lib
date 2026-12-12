import Langlands.Representation.RealReductive.HilbertCoefficientShift
import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.ChamberPointRootKernel
import Langlands.Representation.RealReductive.ZeroReductiveProjection
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Langlands.Representation.Archimedean.AdmissibleGKSchur

/-! # Exponential growth of matrix coefficients on the split component -/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace TensorProduct Topology

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace SplitGrowth

open CoefficientShift

omit [IsTopologicalGroup G] in
/-- Joint continuity of the action bounds the operator norm near the identity. -/
theorem exists_nhds_norm_action_le (π : HilbertRepresentation.{v, w} G) :
    ∃ U ∈ 𝓝 (1 : G), ∃ M : ℝ, 1 ≤ M ∧ ∀ g ∈ U, ‖π.action g‖ ≤ M := by
  have hc : ContinuousAt (fun p : G × π.Space => π.action p.1 p.2) ((1 : G), (0 : π.Space)) :=
    π.continuous_action.continuousAt
  have h0 : (fun p : G × π.Space => π.action p.1 p.2) ((1 : G), (0 : π.Space)) = 0 :=
    map_zero _
  have hball : Metric.ball (0 : π.Space) 1 ∈
      𝓝 ((fun p : G × π.Space => π.action p.1 p.2) ((1 : G), (0 : π.Space))) := by
    rw [h0]
    exact Metric.ball_mem_nhds _ one_pos
  have hpre : (fun p : G × π.Space => π.action p.1 p.2) ⁻¹' Metric.ball (0 : π.Space) 1 ∈
      𝓝 ((1 : G), (0 : π.Space)) := hc hball
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨U, hU, V, hV, hUV⟩ := hpre
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨U, hU, max 1 (2 / ε), le_max_left _ _, fun g hg => ?_⟩
  refine ContinuousLinearMap.opNorm_le_of_shell hε (by positivity) (c := (2 : ℂ))
    (by norm_num) fun x hx1 hx2 => ?_
  have hx : π.action g x ∈ Metric.ball (0 : π.Space) 1 :=
    hUV (Set.mk_mem_prod hg (hεV (mem_ball_zero_iff.mpr hx2)))
  rw [mem_ball_zero_iff] at hx
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num] at hx1
  have h1 : 1 ≤ 2 / ε * ‖x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hx1
    linarith
  calc ‖π.action g x‖ ≤ 1 := hx.le
    _ ≤ 2 / ε * ‖x‖ := h1
    _ ≤ max 1 (2 / ε) * ‖x‖ := by gcongr; exact le_max_right _ _

/-- `exp (n H) = (exp H)ⁿ` on the split part. -/
theorem splitPartExp_nsmul (P₀ : ParabolicPair R) (n : ℕ) (H : P₀.splitPart) :
    P₀.splitPartExp (n • H) = P₀.splitPartExp H ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, P₀.splitPartExp_zero]
  | succ n ih => rw [succ_nsmul, P₀.splitPartExp_add, ih, pow_succ]

/-- The coordinates of the split part in its standard basis. -/
abbrev splitCoordinates (P₀ : ParabolicPair R) :
    P₀.splitPart ≃ₗ[ℝ] (Fin (Module.finrank ℝ P₀.splitPart) → ℝ) :=
  (Module.finBasis ℝ P₀.splitPart).equivFun

/-- **Exponential bound on the split part**: `‖π(exp H)‖ ≤ A e^{B ‖H‖}` for the sup norm of
the coordinates of `H`. -/
theorem exists_norm_action_splitPartExp_le (π : HilbertRepresentation.{v, w} G)
    (P₀ : ParabolicPair R) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ H : P₀.splitPart,
      ‖π.action (P₀.splitPartExp H : G)‖ ≤ A * Real.exp (B * ‖splitCoordinates P₀ H‖) := by
  obtain ⟨U, hU, M, hM, hMU⟩ := exists_nhds_norm_action_le π
  let e := (splitCoordinates P₀).symm
  have he : Continuous fun c : Fin (Module.finrank ℝ P₀.splitPart) → ℝ => e c :=
    haveI : ContinuousAdd 𝔸 := IsModuleTopology.toContinuousAdd ℝ 𝔸
    (IsModuleTopology.continuous_of_linearMap
      (P₀.splitPart.subtype.comp e.toLinearMap)).subtype_mk _
  have hcont : Continuous fun c : Fin (Module.finrank ℝ P₀.splitPart) → ℝ =>
      (P₀.splitPartExp (e c) : G) :=
    continuous_subtype_val.comp (P₀.continuous_splitPartExp.comp he)
  have h0 : (P₀.splitPartExp (e 0) : G) = 1 := by
    rw [map_zero, P₀.splitPartExp_zero, OneMemClass.coe_one]
  have hpre : (fun c => (P₀.splitPartExp (e c) : G)) ⁻¹' U ∈
      𝓝 (0 : Fin (Module.finrank ℝ P₀.splitPart) → ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hU)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hpre
  have hM0 : (0 : ℝ) < M := by linarith
  refine ⟨M, Real.log M / r, hM0, div_nonneg (Real.log_nonneg hM) hr.le, fun H => ?_⟩
  set c := splitCoordinates P₀ H with hc
  set n : ℕ := ⌊‖c‖ / r⌋₊ + 1 with hn_def
  have hn : (0 : ℝ) < n := by positivity
  have hnc : ‖c‖ / r < n := by
    rw [hn_def]
    push_cast
    exact Nat.lt_floor_add_one _
  have hnle : (n : ℝ) ≤ ‖c‖ / r + 1 := by
    rw [hn_def]
    push_cast
    have := Nat.floor_le (div_nonneg (norm_nonneg c) hr.le)
    linarith
  let H' : P₀.splitPart := (n : ℝ)⁻¹ • H
  have hH : H = n • H' := by
    simp only [H']
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hH'U : (P₀.splitPartExp H' : G) ∈ U := by
    have hmem : splitCoordinates P₀ H' ∈
        Metric.ball (0 : Fin (Module.finrank ℝ P₀.splitPart) → ℝ) r := by
      rw [mem_ball_zero_iff, LinearEquiv.map_smul, norm_smul, Real.norm_eq_abs,
        abs_inv, Nat.abs_cast, ← hc, inv_mul_lt_iff₀ hn]
      rw [div_lt_iff₀ hr] at hnc
      linarith
    have := hrU hmem
    simpa [e] using this
  have hpow : ‖π.action (P₀.splitPartExp H : G)‖ ≤ M ^ n := by
    rw [hH, splitPartExp_nsmul, SubmonoidClass.coe_pow, map_pow]
    calc ‖π.action (P₀.splitPartExp H' : G) ^ n‖
        ≤ ‖π.action (P₀.splitPartExp H' : G)‖ ^ n := norm_pow_le' _ (by omega)
      _ ≤ M ^ n := pow_le_pow_left₀ (norm_nonneg _) (hMU _ hH'U) n
  calc ‖π.action (P₀.splitPartExp H : G)‖ ≤ M ^ n := hpow
    _ = Real.exp (n * Real.log M) := by rw [Real.exp_nat_mul, Real.exp_log hM0]
    _ ≤ Real.exp ((‖c‖ / r + 1) * Real.log M) := by
        gcongr
        exact Real.log_nonneg hM
    _ = M * Real.exp (Real.log M / r * ‖c‖) := by
        rw [show (‖c‖ / r + 1) * Real.log M = Real.log M / r * ‖c‖ + Real.log M by ring,
          Real.exp_add, Real.exp_log hM0, mul_comm]

/-- The sum of the positive roots. -/
def rootSum (P₀ : ParabolicPair R) : Module.Dual ℝ P₀.splitPart :=
  ∑ α ∈ P₀.positiveRoots_finite.toFinset, α

/-- **Cone inequality.** A linear form on `𝔞` vanishing on the common kernel of the positive
roots is bounded on the closed positive chamber by a multiple of the sum of the positive
roots. -/
theorem exists_abs_le_rootSum (P₀ : ParabolicPair R) (ℓ : Module.Dual ℝ P₀.splitPart)
    (hℓ : ∀ T : P₀.splitPart, (∀ α ∈ P₀.positiveRoots, α T = 0) → ℓ T = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ P₀.closedPositiveChamber, |ℓ H| ≤ C * rootSum P₀ H := by
  classical
  set s := P₀.positiveRoots_finite.toFinset with hs
  have hspan : ℓ ∈ Submodule.span ℝ
      (Set.range fun α : s => (α : Module.Dual ℝ P₀.splitPart)) := by
    apply mem_span_of_iInf_ker_le_ker
    intro T hT
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hT
    rw [LinearMap.mem_ker]
    exact hℓ T fun α hα => hT ⟨α, (Set.Finite.mem_toFinset _).mpr hα⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  refine ⟨∑ α : s, |c α|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun H hH => ?_⟩
  have hpos : ∀ α ∈ s, 0 ≤ α H := fun α hα => hH α ((Set.Finite.mem_toFinset _).mp hα)
  have hle : ∀ α : s, (α : Module.Dual ℝ P₀.splitPart) H ≤ rootSum P₀ H := fun α => by
    rw [rootSum, LinearMap.sum_apply]
    exact Finset.single_le_sum hpos α.2
  rw [← hc, LinearMap.sum_apply]
  calc |∑ α : s, (c α • (α : Module.Dual ℝ P₀.splitPart)) H|
      ≤ ∑ α : s, |(c α • (α : Module.Dual ℝ P₀.splitPart)) H| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α : s, |c α| * rootSum P₀ H := by
        gcongr with α
        rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hpos α α.2)]
        exact mul_le_mul_of_nonneg_left (hle α) (abs_nonneg _)
    _ = (∑ α : s, |c α|) * rootSum P₀ H := by rw [Finset.sum_mul]

/-- An element of `𝔞` on which every positive root vanishes commutes with `𝔤`. -/
theorem commute_of_rootKernel (P₀ : ParabolicPair R) {T : P₀.splitPart}
    (hT : ∀ α ∈ P₀.positiveRoots, α T = 0) (Y : R.lieAlgebra) : Commute (T : 𝔸) (Y : 𝔸) := by
  have hY : (Y : 𝔸) ∈ ⨆ α : Module.Dual ℝ P₀.splitPart, P₀.rootSpace α := by
    rw [ParabolicPair.iSup_rootSpace_eq_lieAlgebra]
    exact Y.2
  refine Submodule.iSup_induction (fun α => P₀.rootSpace α)
    (motive := fun Z => Commute (T : 𝔸) Z) hY ?_ (Commute.zero_right _)
    (fun _ _ h₁ h₂ => h₁.add_right h₂)
  intro α Z hZ
  have hαT : α T • Z = 0 := by
    by_cases hα0 : α = 0
    · rw [hα0, LinearMap.zero_apply, zero_smul]
    by_cases hZ0 : Z = 0
    · rw [hZ0, smul_zero]
    have hroot : P₀.IsRoot α := ⟨hα0, fun h => hZ0 (by
      rw [h] at hZ
      exact (Submodule.mem_bot ℝ).mp hZ)⟩
    have hreg := P₀.isRoot_apply_regularElement_ne_zero hroot
    rcases lt_or_gt_of_ne hreg with hneg | hpos
    · have h' := hT (-α) ⟨P₀.isRoot_neg hroot, by rw [LinearMap.neg_apply]; linarith⟩
      rw [LinearMap.neg_apply, neg_eq_zero] at h'
      rw [h', zero_smul]
    · rw [hT α ⟨hroot, hpos⟩, zero_smul]
  have h := (P₀.mem_rootSpace.mp hZ).2 T
  rw [hαT, sub_eq_zero] at h
  exact h

/-- Such an element lies in the split component of the centre of `𝔤`. -/
theorem mem_lieSplitComponent_of_rootKernel (P₀ : ParabolicPair R) {T : P₀.splitPart}
    (hT : ∀ α ∈ P₀.positiveRoots, α T = 0) :
    (⟨T, P₀.splitPart_le T.2⟩ : R.lieAlgebra) ∈ R.lieSplitComponent :=
  R.mem_lieSplitComponent_iff_commute.mpr
    ⟨P₀.dagger_eq _ T.2, fun Y => commute_of_rootKernel P₀ hT Y⟩

/-- The common kernel in `𝔞` of the positive roots. -/
def rootKernel (P₀ : ParabolicPair R) : Submodule ℝ P₀.splitPart :=
  ⨅ α ∈ P₀.positiveRoots, LinearMap.ker α

theorem mem_rootKernel (P₀ : ParabolicPair R) {T : P₀.splitPart} :
    T ∈ rootKernel P₀ ↔ ∀ α ∈ P₀.positiveRoots, α T = 0 := by
  simp only [rootKernel, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The sum of the positive roots is nonnegative on the closed positive chamber. -/
theorem rootSum_nonneg (P₀ : ParabolicPair R) {H : P₀.splitPart}
    (hH : H ∈ P₀.closedPositiveChamber) : 0 ≤ rootSum P₀ H := by
  rw [rootSum, LinearMap.sum_apply]
  exact Finset.sum_nonneg fun α hα => hH α ((Set.Finite.mem_toFinset _).mp hα)

/-- An element of `𝔞`, viewed in `𝔤`. -/
def toLie (P₀ : ParabolicPair R) (T : P₀.splitPart) : R.lieAlgebra :=
  ⟨T, P₀.splitPart_le T.2⟩

theorem toLie_add (P₀ : ParabolicPair R) (T T' : P₀.splitPart) :
    toLie P₀ (T + T') = toLie P₀ T + toLie P₀ T' :=
  Subtype.ext rfl

theorem toLie_smul (P₀ : ParabolicPair R) (r : ℝ) (T : P₀.splitPart) :
    toLie P₀ (r • T) = r • toLie P₀ T :=
  Subtype.ext rfl

section HarishChandra

variable {π : HilbertRepresentation.{v, w} G}
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}

/-- If `exp (t T)` is central in `G` for every `t`, then `dπ(T)` commutes with `K`. -/
theorem commute_compact_of_central (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    {T : R.lieAlgebra} (hT : ∀ t : ℝ, R.exp (t • T) ∈ Subgroup.center G)
    (k : R.maximalCompact) : Commute (dπ ((1 : ℂ) ⊗ₜ[ℝ] T)) (ρ k) := by
  refine LinearMap.ext fun x => ?_
  apply Subtype.ext
  change vec (dπ ((1 : ℂ) ⊗ₜ[ℝ] T) (ρ k x)) = vec (ρ k (dπ ((1 : ℂ) ⊗ₜ[ℝ] T) x))
  have hρ : vec (ρ k x) = π.action (k : G) (vec x) := h.1 k x
  have hρ' : vec (ρ k (dπ ((1 : ℂ) ⊗ₜ[ℝ] T) x)) =
      π.action (k : G) (vec (dπ ((1 : ℂ) ⊗ₜ[ℝ] T) x)) := h.1 k _
  rw [hρ']
  have h1 := hasDerivAt_action_exp_smul_dπ h T (ρ k x) 0
  have h2 := hasDerivAt_action_exp_smul_dπ h T x 0
  simp only [zero_smul, R.exp_zero, map_one, one_apply_eq_self] at h1 h2
  have h3 : HasDerivAt (fun t : ℝ => π.action (k : G) (π.action (R.exp (t • T)) (vec x)))
      (π.action (k : G) (vec (dπ ((1 : ℂ) ⊗ₜ[ℝ] T) x))) 0 :=
    ((π.action (k : G)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  refine h1.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  change π.action (R.exp (t • T)) (vec (ρ k x)) =
    π.action (k : G) (π.action (R.exp (t • T)) (vec x))
  rw [hρ, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
    (Subgroup.mem_center_iff.mp (hT t) (k : G))]

/-- For `T` central in `𝔤`, `dπ(T)` commutes with `dπ(Z)`. -/
theorem commute_lie_of_mem_center {T : R.lieAlgebra}
    (hT : T ∈ LieAlgebra.center ℝ R.lieAlgebra) (Z : R.complexLieAlgebra) :
    Commute (dπ ((1 : ℂ) ⊗ₜ[ℝ] T)) (dπ Z) := by
  have hz : ⁅Z, (1 : ℂ) ⊗ₜ[ℝ] T⁆ = 0 := by
    induction Z using TensorProduct.inductionOn with
    | tmul a Y =>
      have hY := (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra T).mp hT Y
      simp [LieAlgebra.ExtendScalars.bracket_tmul, hY]
    | add Y W hY hW => rw [add_lie, hY, hW, add_zero]
  refine (commute_iff_lie_eq.mpr ?_).symm
  rw [← LieHom.map_lie, hz, map_zero]

/-- **Schur's lemma for the split centre.** On an irreducible admissible Harish-Chandra
module, an element of `𝔞` killed by every positive root acts by a scalar. -/
theorem exists_scalar_of_rootKernel (hR : R.IsInnerType)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hadm : Archimedean.IsAdmissible π.action R.maximalCompact)
    (hirr : Archimedean.IsIrreducibleGKModule ρ dπ) (P₀ : ParabolicPair R) {T : P₀.splitPart}
    (hT : ∀ α ∈ P₀.positiveRoots, α T = 0) :
    ∃ c : ℂ, dπ ((1 : ℂ) ⊗ₜ[ℝ] (⟨T, P₀.splitPart_le T.2⟩ : R.lieAlgebra)) =
      algebraMap ℂ (Module.End ℂ (harishChandraSpace R π.toFrechet)) c := by
  have hTs := mem_lieSplitComponent_of_rootKernel P₀ hT
  have hcen (t : ℝ) : R.exp (t • (⟨T, P₀.splitPart_le T.2⟩ : R.lieAlgebra)) ∈
      Subgroup.center G :=
    R.splitComponent_le_center hR (R.exp_mem_splitComponent (R.lieSplitComponent.smul_mem t hTs))
  exact hirr.exists_eq_algebraMap_of_commute (isAdmissibleGKModule_of_isHarishChandraModuleOf hadm h)
    h.2.2.1 h.2.2.2.1 _ (fun k => commute_compact_of_central h hcen k)
    (fun Z => commute_lie_of_mem_center hTs.2 Z)

/-- If `dπ(T)` acts by the scalar `c`, then `π(exp (t T))` acts on Harish-Chandra vectors by
`e^{t c}`. -/
theorem action_exp_smul_eq_of_scalar (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (T : R.lieAlgebra) (c : ℂ) (hc : ∀ w, dπ ((1 : ℂ) ⊗ₜ[ℝ] T) w = c • w)
    (w : harishChandraSpace R π.toFrechet) (t : ℝ) :
    π.action (R.exp (t • T)) (vec w) = Complex.exp (t * c) • vec w := by
  let u : ℝ → π.Space := fun s => π.action (R.exp (s • T)) (vec w)
  have hu (s : ℝ) : HasDerivAt u (c • u s) s := by
    have := hasDerivAt_action_exp_smul_dπ h T w s
    rwa [hc, vec_smul, map_smul] at this
  let φ : ℝ → π.Space := fun s => Complex.exp ((s : ℂ) * -c) • u s
  have hφ (s : ℝ) : HasDerivAt φ 0 s := by
    have he : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * -c))
        (Complex.exp ((s : ℂ) * -c) * (1 * -c)) s :=
      ((hasDerivAt_id s).ofReal_comp.mul_const (-c)).cexp
    have h2 := he.smul (hu s)
    have hz : Complex.exp ((s : ℂ) * -c) • c • u s +
        (Complex.exp ((s : ℂ) * -c) * (1 * -c)) • u s = 0 := by
      rw [smul_smul, ← add_smul]
      rw [show Complex.exp ((s : ℂ) * -c) * c +
        Complex.exp ((s : ℂ) * -c) * (1 * -c) = 0 by ring, zero_smul]
    rw [hz] at h2
    exact h2
  have hconst : φ t = φ 0 :=
    is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt) (fun s => (hφ s).deriv) t 0
  have hφ0 : φ 0 = vec w := by
    simp only [φ, u, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
      zero_smul, R.exp_zero, map_one, one_apply_eq_self]
  rw [hφ0] at hconst
  have := congrArg (fun y : π.Space => Complex.exp ((t : ℂ) * c) • y) hconst
  simp only [φ, u, smul_smul, ← Complex.exp_add, mul_neg, add_neg_cancel, Complex.exp_zero,
    one_smul] at this
  exact this

/-- **Uniform exponential bound on the closed chamber.** For an irreducible admissible
Harish-Chandra module of a Hilbert representation (inner type), there are a linear form `η`
on `𝔞` and a constant `A` with `|⟨x, π(exp H) w⟩| ≤ A ‖x‖ ‖w‖ e^{η(H)}` for every vector `x`,
every Harish-Chandra vector `w` and every `H` in the closed positive chamber. -/
theorem exists_coefficient_bound (hR : R.IsInnerType)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hadm : Archimedean.IsAdmissible π.action R.maximalCompact)
    (hirr : Archimedean.IsIrreducibleGKModule ρ dπ) (P₀ : ParabolicPair R) :
    ∃ (η : Module.Dual ℝ P₀.splitPart) (A : ℝ), 0 < A ∧
      ∀ (x : π.Space) (w : harishChandraSpace R π.toFrechet),
        ∀ H ∈ P₀.closedPositiveChamber,
          ‖⟪x, π.action (P₀.splitPartExp H : G) (vec w)⟫_ℂ‖ ≤
            A * ‖x‖ * ‖vec w‖ * Real.exp (η H) := by
  classical
  -- a projection of `𝔞` onto the common kernel of the positive roots
  obtain ⟨K', hK'⟩ := (rootKernel P₀).exists_isCompl
  let p : P₀.splitPart →ₗ[ℝ] rootKernel P₀ := Submodule.projectionOnto _ _ hK'
  let pz : P₀.splitPart →ₗ[ℝ] P₀.splitPart := (rootKernel P₀).subtype ∘ₗ p
  have hpz (T : P₀.splitPart) (hT : T ∈ rootKernel P₀) : pz T = T :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hK' ⟨T, hT⟩)
  -- the scalar by which the common kernel acts
  have := hirr.1
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : harishChandraSpace R π.toFrechet)
  have hsc (T : rootKernel P₀) :
      ∃ c : ℂ, ∀ u, dπ ((1 : ℂ) ⊗ₜ[ℝ] toLie P₀ (T : P₀.splitPart)) u = c • u := by
    obtain ⟨c, hc⟩ := exists_scalar_of_rootKernel hR h hadm hirr P₀
      ((mem_rootKernel P₀).mp T.2)
    refine ⟨c, fun u => ?_⟩
    rw [toLie, hc, Module.algebraMap_end_apply]
  choose lam hlam using hsc
  have hlam_add (T T' : rootKernel P₀) : lam (T + T') = lam T + lam T' := by
    apply smul_left_injective ℂ hv₀
    change lam (T + T') • v₀ = (lam T + lam T') • v₀
    rw [add_smul, ← hlam, ← hlam, ← hlam, Submodule.coe_add, toLie_add,
      TensorProduct.tmul_add, map_add, LinearMap.add_apply]
  have hlam_smul (r : ℝ) (T : rootKernel P₀) : lam (r • T) = r • lam T := by
    apply smul_left_injective ℂ hv₀
    change lam (r • T) • v₀ = (r • lam T) • v₀
    rw [Complex.real_smul, mul_smul, ← hlam, ← hlam, Submodule.coe_smul, toLie_smul,
      one_tmul_real_smul, map_smul, LinearMap.smul_apply]
  let lamL : rootKernel P₀ →ₗ[ℝ] ℂ :=
    { toFun := lam, map_add' := hlam_add, map_smul' := hlam_smul }
  -- growth of the operator norm along the split part
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_norm_action_splitPartExp_le π P₀
  -- cone inequality for the coordinates of `H - pz H`
  let ℓ : Fin (Module.finrank ℝ P₀.splitPart) → Module.Dual ℝ P₀.splitPart := fun i =>
    (LinearMap.proj i).comp ((splitCoordinates P₀).toLinearMap.comp (LinearMap.id - pz))
  have hℓ (i : Fin (Module.finrank ℝ P₀.splitPart)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ H ∈ P₀.closedPositiveChamber, |ℓ i H| ≤ C * rootSum P₀ H := by
    refine exists_abs_le_rootSum P₀ (ℓ i) fun T hT => ?_
    have h0 : (LinearMap.id - pz : P₀.splitPart →ₗ[ℝ] P₀.splitPart) T = 0 := by
      rw [LinearMap.sub_apply, LinearMap.id_apply, hpz T ((mem_rootKernel P₀).mpr hT), sub_self]
    simp only [ℓ, LinearMap.comp_apply, h0, map_zero]
  choose C hC0 hC using hℓ
  set C' := ∑ i, C i with hC'
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun i _ => hC0 i
  let η : Module.Dual ℝ P₀.splitPart :=
    Complex.reLm.comp (lamL.comp p) + (B * C') • rootSum P₀
  refine ⟨η, A, hA, fun x w H hH => ?_⟩
  have hs := rootSum_nonneg P₀ hH
  have hcoord : ‖splitCoordinates P₀ (H - pz H)‖ ≤ C' * rootSum P₀ H := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC'0 hs)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    have hi : splitCoordinates P₀ (H - pz H) i = ℓ i H := by
      simp only [ℓ, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearEquiv.coe_coe]
    rw [hi]
    calc |ℓ i H| ≤ C i * rootSum P₀ H := hC i H hH
      _ ≤ C' * rootSum P₀ H := by
        gcongr
        exact Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i)
  have hscal : π.action (P₀.splitPartExp (pz H) : G) (vec w) =
      Complex.exp (lam (p H)) • vec w := by
    have := action_exp_smul_eq_of_scalar h (toLie P₀ (pz H)) (lam (p H)) (hlam (p H)) w 1
    rw [one_smul, Complex.ofReal_one, one_mul] at this
    rw [P₀.coe_splitPartExp]
    exact this
  have hsplit : (P₀.splitPartExp H : G) =
      P₀.splitPartExp (H - pz H) * P₀.splitPartExp (pz H) := by
    rw [← Subgroup.coe_mul, ← P₀.splitPartExp_add, sub_add_cancel]
  have hvec : π.action (P₀.splitPartExp H : G) (vec w) =
      Complex.exp (lam (p H)) • π.action (P₀.splitPartExp (H - pz H) : G) (vec w) := by
    rw [hsplit, map_mul, mul_apply_eq_comp, hscal, map_smul]
  have hηH : η H = (lam (p H)).re + B * C' * rootSum P₀ H := rfl
  rw [hvec, inner_smul_right, norm_mul, Complex.norm_exp]
  calc Real.exp (lam (p H)).re *
        ‖⟪x, π.action (P₀.splitPartExp (H - pz H) : G) (vec w)⟫_ℂ‖
      ≤ Real.exp (lam (p H)).re *
          (‖x‖ * (‖π.action (P₀.splitPartExp (H - pz H) : G)‖ * ‖vec w‖)) := by
        gcongr
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ Real.exp (lam (p H)).re *
          (‖x‖ * (A * Real.exp (B * C' * rootSum P₀ H) * ‖vec w‖)) := by
        gcongr
        refine (hAB _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hcoord hB
    _ = A * ‖x‖ * ‖vec w‖ * Real.exp (η H) := by
        rw [hηH, Real.exp_add]
        ring

end HarishChandra

end SplitGrowth

end Langlands.RealReductive
