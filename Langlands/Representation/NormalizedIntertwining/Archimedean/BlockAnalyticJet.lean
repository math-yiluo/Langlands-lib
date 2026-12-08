import Langlands.Global.ArchimedeanCompactComponentCoverageProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockLaplacianAnalyticity
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Uniqueness from right jets on the compact subgroup -/

noncomputable section

open Set Filter
open scoped Classical ContDiff Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear

variable {F : Type} [RCLike F] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) F
local notation "GL" => Langlands.GeneralLinear n F
local notation "S" => Set.ofPred (fun A : M => IsUnit A)

private theorem iteratedFDeriv_unitsExtension_eq_zero {f : GL → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) {g : GL}
    (hg : ∀ w : List M, iteratedRightDerivative F w f g = 0) :
    ∀ j, iteratedFDeriv ℝ j (unitsExtension f) (g : M) = 0 := by
  have hS : IsOpen S := isOpen_setOf_isUnit_matrix
  have hmem : (g : M) ∈ S := g.isUnit
  have hnhds := hS.mem_nhds hmem
  suffices hall : ∀ j (w : List M), iteratedFDeriv ℝ j
      (unitsExtension (iteratedRightDerivative F w f)) (g : M) = 0 from
    fun j => hall j []
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro w
    cases j with
    | zero =>
      ext Y
      simpa only [iteratedFDeriv_zero_apply, unitsExtension_val, zero_apply] using hg w
    | succ r =>
      let u := iteratedRightDerivative F w f
      let U := unitsExtension u
      let L := ContinuousLinearMap.mul ℝ M
      let D (x : M) : M →L[ℝ] ℂ := (fderiv ℝ U x).comp (L x)
      let T (x : M) : M →L[ℝ] M := L (Ring.inverse x)
      have hu := contMDiff_iteratedRightDerivative hf w
      have hU := contDiffOn_unitsExtension hu
      have hD : ContDiffOn ℝ ∞ D S :=
        (hU.fderiv_of_isOpen hS (by simp)).clm_comp L.contDiff.contDiffOn
      have hT : ContDiffOn ℝ ∞ T S := by
        intro x hx
        obtain ⟨a, rfl⟩ := (show IsUnit x from hx)
        exact (L.contDiff.contDiffAt.comp _ (contDiffAt_ringInverse ℝ a)).contDiffWithinAt
      have hDzero (i : ℕ) (hi : i ≤ r) : iteratedFDeriv ℝ i D (g : M) = 0 := by
        ext Y X
        have he := iteratedFDerivWithin_clm_apply_const_apply hS.uniqueDiffOn hD
          (show (i : ℕ∞ω) ≤ ∞ by simp) hmem (u := X) (m := Y)
        rw [iteratedFDerivWithin_of_isOpen i hS hmem,
          iteratedFDerivWithin_of_isOpen i hS hmem] at he
        have heq : (fun x => D x X) =ᶠ[𝓝 (g : M)]
            unitsExtension (iteratedRightDerivative F (X :: w) f) := by
          filter_upwards [hnhds] with x hx
          obtain ⟨a, rfl⟩ := (show IsUnit x from hx)
          change fderiv ℝ U (a : M) ((a : M) * X) =
            unitsExtension (rightDerivative (matrixModel F n) X u) (a : M)
          rw [unitsExtension_val, rightDerivative_eq_fderiv hu]
        rw [← he, (heq.iteratedFDeriv ℝ i).eq_of_nhds,
          ih i (Nat.lt_succ_of_le hi) (X :: w)]
        rfl
      have hcomp := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear
        (G := M →L[ℝ] ℂ) (ContinuousLinearMap.compL ℝ M M ℂ) hD hT hS.uniqueDiffOn hmem
        (show (r : ℕ∞ω) ≤ ∞ by simp)
      have hsum : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i D S (g : M)‖ *
          ‖iteratedFDerivWithin ℝ (r - i) T S (g : M)‖) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [iteratedFDerivWithin_of_isOpen i hS hmem,
          hDzero i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), norm_zero, mul_zero, zero_mul]
      rw [hsum, mul_zero, iteratedFDerivWithin_of_isOpen r hS hmem] at hcomp
      have heq : (fun x => (D x).comp (T x)) =ᶠ[𝓝 (g : M)] fderiv ℝ U := by
        filter_upwards [hnhds] with x hx
        obtain ⟨a, rfl⟩ := (show IsUnit x from hx)
        ext X
        change fderiv ℝ U (a : M) ((a : M) * (Ring.inverse (a : M) * X)) =
          fderiv ℝ U (a : M) X
        rw [Ring.inverse_unit, Units.mul_inv_cancel_left]
      have hr : iteratedFDeriv ℝ r (fderiv ℝ U) (g : M) = 0 := by
        rw [← (heq.iteratedFDeriv ℝ r).eq_of_nhds]
        exact norm_eq_zero.mp (le_antisymm hcomp (norm_nonneg _))
      change iteratedFDeriv ℝ (r + 1) U (g : M) = 0
      ext Y
      rw [iteratedFDeriv_succ_apply_right, hr]
      rfl

/-- An analytic function with zero right jets at all unitary matrices is identically zero. -/
theorem eq_zero_of_unitary_rightJet {f : GL → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f)
    (ha : AnalyticOnNhd ℝ (unitsExtension f) S)
    (hz : ∀ k ∈ unitaryCompact F n, ∀ w : List M, iteratedRightDerivative F w f k = 0) :
    f = 0 := by
  ext g
  obtain ⟨k, hk, hg⟩ := Langlands.Global.ArchimedeanGL.exists_unitary_mem_connectedComponent g
  have hj := iteratedFDeriv_unitsExtension_eq_zero hf (hz k hk)
  let A := (Units.val : GL → M) '' connectedComponent k
  have hA : IsPreconnected A :=
    isPreconnected_connectedComponent.image _ Units.continuous_val.continuousOn
  have hAS : A ⊆ S := by rintro _ ⟨u, _, rfl⟩; exact u.isUnit
  have hbase : (k : M) ∈ A := mem_image_of_mem _ mem_connectedComponent
  have hlocal : unitsExtension f =ᶠ[𝓝 (k : M)] 0 := by
    obtain ⟨p, r, hp⟩ := ha (k : M) k.isUnit
    filter_upwards [Metric.eball_mem_nhds (k : M) hp.r_pos] with y hy
    have hy' : y - (k : M) ∈ Metric.eball 0 r := by
      simpa [edist_eq_enorm_sub] using hy
    have hs : HasSum (fun _ : ℕ => (0 : ℂ)) (unitsExtension f y) := by
      simpa only [hj, zero_apply, smul_zero, add_sub_cancel] using hp.hasSum_iteratedFDeriv hy'
    exact hs.unique hasSum_zero
  have he := (ha.mono hAS).eqOn_zero_of_preconnected_of_eventuallyEq_zero hA hbase hlocal
  simpa only [unitsExtension_val, Pi.zero_apply] using he (mem_image_of_mem Units.val hg)

/-- Pointwise equality of all right jets on the compact subgroup determines an analytic
function on the general linear group. -/
theorem eq_of_unitary_rightJets {f₁ f₂ : GL → ℂ}
    (hs₁ : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f₁)
    (hs₂ : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f₂)
    (ha₁ : AnalyticOnNhd ℝ (unitsExtension f₁) S)
    (ha₂ : AnalyticOnNhd ℝ (unitsExtension f₂) S)
    (he : ∀ k ∈ unitaryCompact F n, ∀ w : List M,
      iteratedRightDerivative F w f₁ k = iteratedRightDerivative F w f₂ k) :
    f₁ = f₂ := by
  have ha : AnalyticOnNhd ℝ (unitsExtension (f₁ - f₂)) S := by
    have h : unitsExtension (f₁ - f₂) = unitsExtension f₁ - unitsExtension f₂ := by
      funext x
      simp only [sub_eq_add_neg, ← neg_one_smul ℂ f₂, unitsExtension_add, unitsExtension_smul,
        Pi.add_apply, Pi.neg_apply, neg_mul, one_mul]
    rw [h]
    exact ha₁.sub ha₂
  apply sub_eq_zero.mp
  refine eq_zero_of_unitary_rightJet (hs₁.sub hs₂) ha fun k hk w => ?_
  have hneg : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ ((-1 : ℂ) • f₂) := by
    change ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (fun x => (-1 : ℂ) * f₂ x)
    simpa only [neg_mul, one_mul] using hs₂.neg
  rw [sub_eq_add_neg, ← neg_one_smul ℂ f₂,
    iteratedRightDerivative_add hs₁ hneg w, iteratedRightDerivative_smul hs₂]
  simp [he k hk w]

open BlockUniformGrowth in
/-- Two smooth realizations of the same right derivative action agree everywhere if their
values agree on the compact subgroup and each vector satisfies a monic Laplacian relation. -/
theorem eq_of_unitaryEval_of_blockLaplacian
    {V : Type*} [AddCommGroup V] [Module ℂ V] (D : M → Module.End ℂ V)
    {E₁ E₂ : V →ₗ[ℂ] (GL → ℂ)}
    (hs₁ : ∀ v, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (E₁ v))
    (hs₂ : ∀ v, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (E₂ v))
    (hD₁ : ∀ X v, E₁ (D X v) = rightDerivative (matrixModel F n) X (E₁ v))
    (hD₂ : ∀ X v, E₂ (D X v) = rightDerivative (matrixModel F n) X (E₂ v))
    (hpol : ∀ v : V, ∃ p : Polynomial ℂ, p.Monic ∧
      Polynomial.aeval (∑ i : Fin (frameCard n), D (frameDir i) ^ 2) p v = 0)
    (he : ∀ v : V, ∀ k ∈ unitaryCompact F n, E₁ v k = E₂ v k) :
    E₁ = E₂ := by
  have hword (E : V →ₗ[ℂ] (GL → ℂ))
      (hD : ∀ Y u, E (D Y u) = rightDerivative (matrixModel F n) Y (E u)) :
      ∀ (a : List M) (u : V),
        iteratedRightDerivative F a (E u) = E ((a.map D).prod u) := by
    intro a
    induction a with
    | nil =>
      intro u
      rfl
    | cons Y a ha =>
      intro u
      change rightDerivative (matrixModel F n) Y (iteratedRightDerivative F a (E u)) =
        E (D Y ((a.map D).prod u))
      rw [ha, hD]
  apply LinearMap.ext
  intro v
  obtain ⟨p, hp, hz⟩ := hpol v
  refine eq_of_unitary_rightJets (hs₁ v) (hs₂ v)
    (analyticOnNhd_unitsExtension_of_blockLaplacian D E₁ hs₁ hD₁ hp hz)
    (analyticOnNhd_unitsExtension_of_blockLaplacian D E₂ hs₂ hD₂ hp hz) ?_
  intro k hk w
  rw [hword E₁ hD₁, hword E₂ hD₂]
  exact he _ k hk

end Langlands.NormalizedIntertwining.Archimedean
