import Langlands.Representation.RealReductive.RhoCoverExponentialDerivatives
import Langlands.Representation.RealReductive.RhoCoverWordCalculus
import Langlands.Representation.RealReductive.CompactCartanTestReductionStatement

/-! # Completion of estimates for compact tests -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup
open Filter Set
open scoped ContDiff _root_.Topology
universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)}

local notation "V" => R.cartanZeroLieAlgebra h
local notation "T" => R.rhoCover h P
local notation "D" => R.rhoCoverIteratedDerivative h P

variable (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
  (hP : R.IsCartanPositiveSystem h P)

local notation "p" => rhoCoverParam hR hh hP
local notation "U" => R.rhoCoverNoncompactRegularSet h P
local notation "S" => R.rhoCoverRegularSet h P

theorem rhoCoverRegularSet_subset_noncompact : S ⊆ U := fun _ hx α hα _ => hx α hα

private theorem dense_param_ne_one (x : T) {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) :
    Dense {Z : V | (R.cartanRootCharacter h α (p x Z).val.1 : ℂ) ≠ 1} := by
  let hI := connectedRealPointsInnerType A G R hR
  have hDirection : ∃ Y : R.cartanZeroLieAlgebra h, α (R.cartanZeroToCartan h Y) ≠ 0 := by
    by_contra! hVanishing
    apply hα.1
    ext X
    have he := hVanishing
      (R.zeroCartanToCartanZeroLieAlgebra hI h (R.zeroCartanProjection hI hh.1 X))
    rw [R.cartanZeroToCartan_zeroCartanToCartanZeroLieAlgebra] at he
    exact (LinearMap.congr_fun (R.cartanRoot_eq_comp_zeroCartanProjection hI hh.1 hα) X).trans he
  obtain ⟨Y, hY⟩ := hDirection
  let z := α (R.cartanZeroToCartan h Y)
  let ξ (x : R.rhoCover h P) : ℂ := R.cartanRootCharacter h α x.val.1
  change Dense {Z | ξ (p x Z) = 1}ᶜ
  apply interior_eq_empty_iff_dense_compl.mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro Z hZ
  let f (t : ℝ) := Z + t • Y
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hz : {W | ξ (p x W) = 1} ∈ 𝓝 (f 0) := by
    simpa only [f, zero_smul, add_zero] using mem_interior_iff_mem_nhds.mp hZ
  have hlocal : (fun t => ξ (p x (f t))) =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 :=
    hf.continuousAt.preimage_mem_nhds hz
  have hformula (t : ℝ) : ξ (p x (f t)) = ξ (p x Z) * Complex.exp (t • z) := by
    rw [show f t = Z + t • Y from rfl, rhoCoverParam_add]
    change (R.cartanRootCharacter h α
      ((p x Z).val.1 * R.cartanZeroExpToSubgroup hR hh.1 (t • Y)) : ℂ) = _
    rw [map_mul, Units.val_mul, R.cartanRootCharacter_cartanZeroExp hR hh hα,
      map_smul, map_smul]
  have hder : HasDerivAt (fun t : ℝ => ξ (p x Z) * Complex.exp (t • z)) (ξ (p x Z) * z) 0 := by
    simpa only [id_eq, zero_smul, Complex.exp_zero, one_smul, one_mul, mul_one] using
      (((hasDerivAt_id (0 : ℝ)).smul_const z).cexp.const_mul (ξ (p x Z)))
  have hzero : (fun t : ℝ => ξ (p x Z) * Complex.exp (t • z)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 := by
    filter_upwards [hlocal] with t ht
    exact (hformula t).symm.trans ht
  exact mul_ne_zero (Units.ne_zero _) hY (hder.deriv.symm.trans (by simpa using hzero.deriv_eq))

theorem dense_param_regular (x : T) : Dense (p x ⁻¹' S) := by
  classical
  have hs (s : Finset (h →ₗ[ℝ] ℂ)) (hs : s ⊆ P) :
      Dense {Z : V | ∀ α ∈ s, (R.cartanRootCharacter h α (p x Z).val.1 : ℂ) ≠ 1} := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      let ξ (Z : V) : ℂ := R.cartanRootCharacter h α (p x Z).val.1
      have hξ : Continuous ξ := Units.continuous_val.comp
        ((R.continuous_cartanRootCharacter h α).comp
          (continuous_fst.comp (continuous_subtype_val.comp (continuous_rhoCoverParam hR hh hP x))))
      have hopen : IsOpen {Z | ξ Z ≠ 1} := (isClosed_eq hξ continuous_const).isOpen_compl
      have hd := dense_param_ne_one hR hh hP x
        ((hP.1 α).mpr (Or.inl (hs (Finset.mem_insert_self _ _))))
      simpa only [Finset.forall_mem_insert, Set.ofPred_and, ξ] using
        hd.inter_of_isOpen_left (ih (fun _ hb => hs (Finset.mem_insert_of_mem hb)))
          hopen
  exact hs P (fun _ ha => ha)

include hR hh hP in
theorem rhoCoverWord_bound_of_regular {B : T → ℂ} (hb : R.IsRhoCoverSmoothOn h P U B)
    (w : List V) {c : ℝ} (hc : ∀ x ∈ S, ‖D w B x‖ ≤ c) : ∀ x ∈ U, ‖D w B x‖ ≤ c := by
  intro x hx
  have ho := isOpen_rhoCoverNoncompactRegularSet.preimage (continuous_rhoCoverParam hR hh hP x)
  have h0 : (0 : V) ∈ p x ⁻¹' U := by rwa [mem_preimage, rhoCoverParam_zero]
  have ht := ((contDiffOn_rhoCoverWord hR hh hP isOpen_rhoCoverNoncompactRegularSet
    hb x w).contDiffAt (ho.mem_nhds h0)).continuousAt.norm
  by_contra! hlt
  have hlt' : c < ‖(D w B ∘ p x) 0‖ := by simpa only [Function.comp_apply, rhoCoverParam_zero]
  obtain ⟨Z, hZ, he⟩ := (dense_param_regular hR hh hP x).inter_nhds_nonempty
    (ht.preimage_mem_nhds (lt_mem_nhds hlt'))
  exact (hc _ hZ).not_gt he

open scoped NNReal
variable {d : R.IwasawaCoordinates}
local notation "I" => List R.zeroGroupLieAlgebra × List R.zeroGroupLieAlgebra × {s : ℝ // 0 ≤ s}
local notation "q" => schwartzSeminormFamily d

private theorem small_sum {f : schwartzSubmodule d} {a : ℕ → schwartzSubmodule d}
    (ha : ∀ i, Tendsto (fun j => q i (a j - f)) atTop (𝓝 0))
    {n : ℕ} (i : Fin n → I) :
    Tendsto (fun j => ∑ k, q (i k) (a j - f)) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ (fun k _ => ha (i k))

include hR hh hP in
private theorem cauchy_word_of_bound {f : schwartzSubmodule d} {a : ℕ → schwartzSubmodule d}
    (ha : ∀ i, Tendsto (fun j => q i (a j - f)) atTop (𝓝 0))
    {E : ℕ → T → ℂ} (hs : ∀ j, R.IsRhoCoverSmoothOn h P U (E j))
    (w : List V) (C : ℝ≥0) {n : ℕ} (i : Fin n → I)
    (hb : ∀ j k, ∀ x ∈ S, ‖D w (E j - E k) x‖ ≤ (C : ℝ) * ∑ l, q (i l) (a j - a k)) :
    UniformCauchySeqOn (fun j => D w (E j)) atTop U := by
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
  have hsmall : Tendsto (fun j => (C : ℝ) * ∑ l, q (i l) (a j - f)) atTop (𝓝 0) := by
    simpa using (small_sum ha i).const_mul (C : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmall.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun j hj k hk x hx => ?_⟩
  have hs' : R.IsRhoCoverSmoothOn h P U (E j - E k) := by
    simp only [isRhoCoverSmoothOn_iff_param hR hh hP] at hs ⊢
    exact fun y hy => (hs j y hy).sub (hs k y hy)
  rw [dist_eq_norm_sub]
  have he := rhoCoverWord_sub hR hh hP isOpen_rhoCoverNoncompactRegularSet (hs j) (hs k) w hx
  rw [Pi.sub_apply] at he
  rw [← he]
  refine (rhoCoverWord_bound_of_regular hR hh hP hs' w (hb j k) x hx).trans_lt ?_
  calc
    _ ≤ (C : ℝ) * ∑ l, (q (i l) (a j - f) + q (i l) (a k - f)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) C.2
      simpa only [sub_sub_sub_cancel_right] using map_sub_le_add (q (i l)) (a j - f) (a k - f)
    _ < ε := by
      rw [Finset.sum_add_distrib, mul_add]
      exact add_halves ε ▸ add_lt_add (hN j hj) (hN k hk)

include hR hh hP in
set_option maxHeartbeats 800000 in
/-- Extend a map on compact tests by a smooth limit, identifying it at regular
points by pointwise convergence there. -/
theorem extend_test_bounds (L : schwartzSubmodule d → T → ℂ)
    (hsub : ∀ f g, EqOn (L f - L g) (L (f - g)) S)
    (hext : ∀ f : schwartzSubmodule d, HasCompactSupport f.val →
      ∃ E, R.IsRhoCoverSmoothOn h P U E ∧ EqOn E (L f) S)
    (hest : ∀ w, ∃ (C : ℝ≥0) (n : ℕ) (i : Fin n → I), ∀ f : schwartzSubmodule d,
      HasCompactSupport f.val → ∀ x ∈ S, ‖D w (L f) x‖ ≤ (C : ℝ) * ∑ k, q (i k) f)
    (f : schwartzSubmodule d) (a : ℕ → schwartzSubmodule d)
    (hc : ∀ j, HasCompactSupport (a j).val)
    (ha : ∀ i, Tendsto (fun j => q i (a j - f)) atTop (𝓝 0))
    (hl : ∀ x ∈ S, Tendsto (fun j => L (a j) x) atTop (𝓝 (L f x))) :
    (∃ B, R.IsRhoCoverSmoothOn h P U B ∧ EqOn B (L f) S) ∧
    ∀ w (C : ℝ≥0) {n : ℕ} (i : Fin n → I),
      (∀ g : schwartzSubmodule d, HasCompactSupport g.val → ∀ x ∈ S,
        ‖D w (L g) x‖ ≤ (C : ℝ) * ∑ k, q (i k) g) →
      ∀ x ∈ S, ‖D w (L f) x‖ ≤ (C : ℝ) * ∑ k, q (i k) f := by
  choose E hs he using fun j => hext (a j) (hc j)
  have hca (w : List V) : UniformCauchySeqOn (fun j => D w (E j)) atTop U := by
    obtain ⟨C, n, i, hi⟩ := hest w
    apply cauchy_word_of_bound hR hh hP ha hs w C i
    intro j k x hx
    have heq : EqOn (E j - E k) (L (a j - a k)) S := by
      intro y hy
      rw [Pi.sub_apply, he j hy, he k hy]
      exact hsub _ _ hy
    rw [rhoCoverWord_congr hR hh hP isOpen_rhoCoverRegularSet heq w hx]
    exact hi (a j - a k) ((hc j).sub (hc k)) x hx
  obtain ⟨B,hB,hu⟩ := exists_rhoCoverSmooth_limit hR hh hP isOpen_rhoCoverNoncompactRegularSet hs hca
  have heq : EqOn B (L f) S := by
    intro x hx
    have ht : Tendsto (fun j => E j x) atTop (𝓝 (B x)) :=
      (hu []).tendsto_at (rhoCoverRegularSet_subset_noncompact hx)
    exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun j => he j hx)) (hl x hx)
  refine ⟨⟨B, hB, heq⟩, ?_⟩
  intro w C n i hi x hx
  rw [← rhoCoverWord_congr hR hh hP isOpen_rhoCoverRegularSet heq w hx]
  have ht := ((hu w).tendsto_at (rhoCoverRegularSet_subset_noncompact hx)).norm
  have ht' := ((small_sum ha i).add_const (∑ k, q (i k) f)).const_mul (C : ℝ)
  rw [zero_add] at ht'
  apply le_of_tendsto_of_tendsto ht ht'
  refine Eventually.of_forall fun j => ?_
  dsimp only
  rw [rhoCoverWord_congr hR hh hP isOpen_rhoCoverRegularSet (he j) w hx]
  refine (hi (a j) (hc j) x hx).trans (mul_le_mul_of_nonneg_left ?_ C.2)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  simpa only [sub_add_cancel] using map_add_le_add (q (i k)) (a j - f) f

end Langlands.RealReductive.RealReductiveGroup
