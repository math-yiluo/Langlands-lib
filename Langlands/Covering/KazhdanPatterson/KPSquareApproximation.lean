import Langlands.Covering.KazhdanPatterson.KPFixedCentreSquareClass

/-! # Simultaneous positive approximation for square systems -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson
open Langlands.TraceFormula Filter
open scoped Topology Classical

/-- Evaluation vectors obtained by using the same test in every coordinate. -/
def kpSquareValues {I T : Type} (q : I → T → ℂ) : Set (I → ℂ) :=
  Set.range fun t i => q i t

namespace IsKPSquareSystem

variable {I T : Type} {q : I → T → ℂ}

/-- All square values are real and nonnegative. -/
theorem nonneg (h : IsKPSquareSystem q) (i : I) (t : T) : 0 ≤ (q i t).re := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u,_,_,_,he,_⟩ := h
  rw [he, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

section Columns
variable {G : Type} [Group G] [AddCommGroup T] [Module ℂ T]
  {H : I → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)] (σ : ∀ i, G →* (H i →L[ℂ] H i))
  {κ : I → Type} (u : ∀ i, T →ₗ[ℂ] lp (fun _ : κ i => H i) 2)

private theorem norm_sq_sum {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    (x : lp E 2) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (by norm_num) x

/-- A nonzero column family cannot be bounded in norm by finitely many
families with no nonzero intertwiners to it. -/
private theorem concentrate (hσ : ∀ i g x, ‖σ i g x‖ = ‖x‖)
    (ht : ∀ g t, ∃ t', ∀ i k, u i t' k = σ i g (u i t k))
    (j : I) (hu : u j ≠ 0) (S : Finset I)
    (hint : ∀ i ∈ S, ∀ A : H i →L[ℂ] H j, (∀ g x, A (σ i g x) = σ j g (A x)) → A = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t, ‖u j t‖ = 1 ∧ ∀ i ∈ S, ‖u i t‖ ≤ ε := by
  let L := Σ i : S, κ i.val
  let W : L → Type := fun l => H l.1.val
  let p (t : T) (l : L) : W l := u l.1.val t l.2
  have hrow (t : T) (i : S) : HasSum (fun k => ‖p t ⟨i,k⟩‖ ^ 2) (‖u i.val t‖ ^ 2) :=
    norm_sq_sum (u i.val t)
  have hp (t : T) : Summable (fun l => ‖p t l‖ ^ 2) := by
    apply (summable_sigma_of_nonneg fun l => sq_nonneg ‖p t l‖).2
    exact ⟨fun i => (hrow t i).summable, (hasSum_fintype _).summable⟩
  let v : T →ₗ[ℂ] lp W 2 :=
    { toFun t := ⟨p t, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hp t)⟩
      map_add' t s := lp.ext (funext fun l => by
        change p (t + s) l = p t l + p s l
        simp only [p, map_add, lp.coeFn_add, Pi.add_apply])
      map_smul' a t := lp.ext (funext fun l => by
        change p (a • t) l = a • p t l
        simp only [p, map_smul, lp.coeFn_smul, Pi.smul_apply]) }
  have hle (t : T) (i : S) : ‖u i.val t‖ ≤ ‖v t‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← (norm_sq_sum (v t)).tsum_eq]
    change _ ≤ ∑' l, ‖p t l‖ ^ 2
    rw [(hp t).tsum_sigma' (fun i => (hrow t i).summable)]
    simp_rw [fun k => (hrow t k).tsum_eq]
    exact ((hasSum_fintype fun i : S => ‖u i.val t‖ ^ 2).summable).le_tsum i fun _ _ => sq_nonneg _
  have hlarge : ∃ t, ‖v t‖ < ε * ‖u j t‖ := by
    by_contra! hb
    apply hu
    refine LinearMap.ext fun t₀ => lp.ext (funext fun k => ?_)
    let w : T →ₗ[ℂ] H j :=
      { toFun t := u j t k
        map_add' t s := by rw [map_add]; rfl
        map_smul' a t := by rw [map_smul]; rfl }
    have hw : w = 0 := by
      refine hilbertSumIntertwinerDomination G L W (fun l => σ l.1.val) (fun l => hσ l.1.val)
        (H j) (σ j) (fun l => hint _ l.1.property) T v w ?_ ⟨ε⁻¹, fun t => ?_⟩
      · intro g t
        obtain ⟨s, hs⟩ := ht g t
        exact ⟨s, fun l => hs l.1.val l.2, hs j k⟩
      · exact (lp.norm_apply_le_norm (by norm_num) (u j t) k).trans ((le_inv_mul_iff₀ hε).2 (hb t))
    exact congrArg (fun r : T →ₗ[ℂ] H j => r t₀) hw
  obtain ⟨t,ht'⟩ := hlarge
  have hn : 0 < ‖u j t‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt ht') hε.le
  refine ⟨(‖u j t‖⁻¹ : ℂ) • t, ?_, fun i hi => ?_⟩
  · simp [norm_smul, hn.ne']
  · simp only [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [inv_mul_le_iff₀ hn, mul_comm]
    exact (hle t ⟨i,hi⟩).trans ht'.le

end Columns

/-- A single test can approximate arbitrary nonnegative square values
pointwise, subject only to equality on identical square functions. -/
theorem mem_closure (h : IsKPSquareSystem q) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (he : ∀ i j, q i = q j → x i = x j) :
    (fun i => (x i : ℂ)) ∈ closure (Set.range fun t i => q i t) := by
  obtain ⟨G,gG,aT,mT,H,nH,iH,cH,σ,κ,u,hσ,ht,hu,heq,hint⟩ := h
  let _ := gG
  let _ := aT
  let _ := mT
  let _ := nH
  let _ := iH
  let _ := cH
  let y (i : I) := Real.sqrt (x i)
  let r (t : T) (i : I) := ‖u i t‖
  have hr : y ∈ closure (Set.range r) := by
    let shift (z : I → ℝ) := z + y
    have hc : Continuous shift := continuous_id.add continuous_const
    suffices hzero : (0 : I → ℝ) ∈ closure (Set.range fun t => r t - y) by
      refine closure_mono ?_ (image_closure_subset_closure_image hc ⟨0,hzero,zero_add y⟩)
      rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t,(sub_add_cancel (r t) y).symm⟩
    apply mem_closure_iff_nhds.mpr
    intro U hU
    rw [nhds_pi] at hU
    obtain ⟨⟨s,ε⟩,⟨hs,hε⟩,hsub⟩ :=
      (Metric.nhds_basis_ball (x := (0 : ℝ))).pi_self.mem_iff.mp hU
    let S := hs.toFinset
    let P := S.image q
    let δ := ε / (P.card + 1 : ℝ)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have pick (p : T → ℂ) (hp : p ∈ P) :
        ∃ t, ∀ i ∈ S, (q i = p → ‖u i t‖ = y i) ∧ (q i ≠ p → ‖u i t‖ ≤ δ) := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
      have hy : 0 ≤ y j := Real.sqrt_nonneg _
      have hy' : 0 < y j + 1 := by positivity
      obtain ⟨t,hj,ht'⟩ := concentrate σ u hσ ht j (hu j) (S.filter fun i => q i ≠ q j)
        (fun i hi A hA => by
          by_contra hn
          exact (Finset.mem_filter.mp hi).2 (hint i j A hn hA)) (div_pos hδ hy')
      refine ⟨(y j : ℂ) • t, fun i hi => ?_⟩
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hy]
      constructor
      · intro hi'
        have hji : ‖u i t‖ = ‖u j t‖ := by
          have hz := congrArg norm (congrFun hi' t)
          simp only [heq, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hz
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hz
        rw [hji, hj, mul_one, show y i = y j by simp [y, he i j hi']]
      · intro hn
        apply le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
        rw [mul_comm]
        exact (le_div_iff₀ hy').mp (ht' i (Finset.mem_filter.mpr ⟨hi,hn⟩))
    choose! a ha using pick
    let t := ∑ p ∈ P, a p
    refine ⟨r t - y, hsub ?_, ⟨t,rfl⟩⟩
    intro i hi
    have hi' : i ∈ S := hs.mem_toFinset.mpr hi
    have hp : q i ∈ P := Finset.mem_image_of_mem q hi'
    change r t i - y i ∈ Metric.ball (0 : ℝ) ε
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    change |‖u i t‖ - y i| < ε
    rw [← (ha (q i) hp i hi').1 rfl]
    apply lt_of_le_of_lt (abs_norm_sub_norm_le _ _)
    unfold t
    rw [map_sum, ← Finset.sum_erase_eq_sub (f := fun p => u i (a p)) hp]
    refine lt_of_le_of_lt (norm_sum_le_of_le _ (n := fun _ => δ) (fun p h => ?_)) ?_
    · exact (ha p (Finset.mem_erase.mp h).2 i hi').2 (Ne.symm (Finset.mem_erase.mp h).1)
    · rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ < (P.card + 1 : ℝ) * δ := mul_lt_mul_of_pos_right (by
          have hle : ((P.erase (q i)).card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_erase_le
          linarith) hδ
        _ = ε := mul_div_cancel₀ ε (by positivity : (P.card + 1 : ℝ) ≠ 0)
  let sq (z : I → ℝ) (i : I) := (z i : ℂ) ^ 2
  have hs : Continuous sq := continuous_pi fun i => (Complex.continuous_ofReal.comp (continuous_apply i)).pow 2
  have hy : sq y = fun i => (x i : ℂ) := by
    funext i
    simp only [sq, y, ← Complex.ofReal_pow, Real.sq_sqrt (hx i)]
  refine closure_mono ?_ (image_closure_subset_closure_image hs ⟨y,hr,hy⟩)
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  exact ⟨t,funext fun i => heq i t⟩

/-- The constant unit is a pointwise limit of single square tests. -/
theorem one_mem_closure (h : IsKPSquareSystem q) :
    (1 : I → ℂ) ∈ closure (kpSquareValues q) := by
  change (fun _ : I => (1 : ℂ)) ∈ closure (Set.range fun t i => q i t)
  simpa only [Complex.ofReal_one] using h.mem_closure (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => rfl)

end IsKPSquareSystem
end Langlands.KazhdanPatterson
