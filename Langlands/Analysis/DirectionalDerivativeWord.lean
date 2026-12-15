import Langlands.MathlibBase

/-!
# Iterated directional derivatives along words

For a word `[Y₁, …, Y_k]` of vectors of a real normed space `V` and `h : V → F`,
`lineDerivWord [Y₁, …, Y_k] h` is the iterated directional derivative
`z ↦ ∂_{Y₁} (∂_{Y₂} (⋯ ∂_{Y_k} h)) (z)`, where `∂_Y g (z) = d/dt g (z + t Y)` at `t = 0`.
It depends only on the germ of `h` (`lineDerivWord_eventuallyEq`), and on an open set where `h`
is smooth it is the `k`-th derivative evaluated on the word (`lineDerivWord_ofFn`). The norm
of a continuous multilinear map on a finite-dimensional space is bounded by its values on the
tuples of basis vectors (`norm_le_of_forall_basis_le`).
-/

noncomputable section

open Filter Topology Set

open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The iterated directional derivative along a word**:
`lineDerivWord [Y₁, …, Y_k] h = ∂_{Y₁} ⋯ ∂_{Y_k} h` with
`∂_Y g (z) = deriv (fun t => g (z + t • Y)) 0`; the empty word gives `h`. -/
def lineDerivWord (word : List V) (h : V → F) : V → F :=
  word.foldr (fun Y g z => deriv (fun t : ℝ => g (z + t • Y)) 0) h

@[simp]
theorem lineDerivWord_nil (h : V → F) : lineDerivWord [] h = h :=
  rfl

theorem lineDerivWord_cons (Y : V) (word : List V) (h : V → F) (z : V) :
    lineDerivWord (Y :: word) h z = deriv (fun t : ℝ => lineDerivWord word h (z + t • Y)) 0 :=
  rfl

/-- The curve `t ↦ z + t • Y` tends to `z` at `t = 0`. -/
theorem tendsto_add_smul (z Y : V) : Tendsto (fun t : ℝ => z + t • Y) (𝓝 0) (𝓝 z) := by
  have : Continuous (fun t : ℝ => z + t • Y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa using this.tendsto 0

/-- **Locality**: iterated directional derivatives depend only on the germ. -/
theorem lineDerivWord_eventuallyEq (word : List V) {h₁ h₂ : V → F} {z : V}
    (hz : h₁ =ᶠ[𝓝 z] h₂) : lineDerivWord word h₁ =ᶠ[𝓝 z] lineDerivWord word h₂ := by
  induction word with
  | nil => exact hz
  | cons Y word ih =>
    filter_upwards [eventually_eventually_nhds.2 ih] with z' hz'
    rw [lineDerivWord_cons, lineDerivWord_cons]
    exact Filter.EventuallyEq.deriv_eq ((tendsto_add_smul z' Y).eventually hz')

/-- On an open set where `h` is smooth, the iterated directional derivative along the word
`[v 0, …, v (k-1)]` is the `k`-th derivative of `h` evaluated at `v`. -/
theorem lineDerivWord_ofFn {A : Set V} (hA : IsOpen A) {h : V → F} (hh : ContDiffOn ℝ ∞ h A) :
    ∀ (k : ℕ) (v : Fin k → V), ∀ z ∈ A,
      lineDerivWord (List.ofFn v) h z = iteratedFDeriv ℝ k h z v := by
  intro k
  induction k with
  | zero =>
    intro v z _
    simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro v z hz
    rw [List.ofFn_succ, lineDerivWord_cons]
    have hev : (fun t : ℝ => lineDerivWord (List.ofFn fun i => v i.succ) h (z + t • v 0)) =ᶠ[𝓝 0]
        fun t : ℝ => iteratedFDeriv ℝ k h (z + t • v 0) (fun i => v i.succ) := by
      filter_upwards [(tendsto_add_smul z (v 0)).eventually (hA.mem_nhds hz)] with t ht
      exact ih _ _ ht
    rw [hev.deriv_eq]
    have hlt : (k : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k)
    have hdiff : DifferentiableOn ℝ (iteratedFDeriv ℝ k h) A :=
      (hh.differentiableOn_iteratedFDerivWithin (m := k) hlt hA.uniqueDiffOn).congr
        (fun z hz => (iteratedFDerivWithin_of_isOpen k hA hz).symm)
    have hline : HasDerivAt (fun t : ℝ => z + t • v 0) (v 0) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (v 0)).const_add z
    have hcomp := ((hdiff z hz).differentiableAt (hA.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hline (by simp)
    have happ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => V) F
      (fun i => v i.succ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    rw [show (fun t : ℝ => iteratedFDeriv ℝ k h (z + t • v 0) (fun i => v i.succ)) =
      ⇑(ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => V) F (fun i => v i.succ)) ∘
        iteratedFDeriv ℝ k h ∘ (fun t : ℝ => z + t • v 0) from rfl, happ.deriv,
      iteratedFDeriv_succ_apply_left]
    rfl

/-- **Basis bound for multilinear maps.** On a finite-dimensional space with basis `b`, a
continuous multilinear map bounded by `K` on the tuples of basis vectors has norm at most
`(∑ j ‖b.coord j‖)^k K`. -/
theorem norm_le_of_forall_basis_le [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℝ V) {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) F) {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ r : Fin k → ι, ‖M (fun i => b (r i))‖ ≤ K) :
    ‖M‖ ≤ (∑ j, ‖LinearMap.toContinuousLinearMap (b.coord j)‖) ^ k * K := by
  set c : ℝ := ∑ j, ‖LinearMap.toContinuousLinearMap (b.coord j)‖ with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hcoord : ∀ (j : ι) (x : V), |b.repr x j| ≤ ‖LinearMap.toContinuousLinearMap (b.coord j)‖ * ‖x‖ :=
    fun j x => by
      have := (LinearMap.toContinuousLinearMap (b.coord j)).le_opNorm x
      simpa [Real.norm_eq_abs] using this
  have hv : v = fun i => ∑ j, b.repr (v i) j • b j := funext fun i => (b.sum_repr (v i)).symm
  calc ‖M v‖ = ‖M (fun i => ∑ j, b.repr (v i) j • b j)‖ := by rw [← hv]
    _ = ‖∑ r : Fin k → ι, M (fun i => b.repr (v i) (r i) • b (r i))‖ := by rw [M.map_sum]
    _ = ‖∑ r : Fin k → ι, (∏ i, b.repr (v i) (r i)) • M (fun i => b (r i))‖ := by
      simp_rw [M.map_smul_univ]
    _ ≤ ∑ r : Fin k → ι, (∏ i, |b.repr (v i) (r i)|) * K := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_left (hM r) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = (∏ i, ∑ j, |b.repr (v i) j|) * K := by
      rw [← Finset.sum_mul, Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ (∏ i, c * ‖v i‖) * K := by
      refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun i _ => ?_) hK
      rw [hc, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hcoord j (v i)
    _ = c ^ k * K * ∏ i, ‖v i‖ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring

end Langlands.Analysis
