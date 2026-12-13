import Langlands.Representation.RealReductive.PositivePartitionCancellationStatement
import Langlands.Analysis.FiniteNatLatticeSummabilityProof
import Mathlib.Analysis.PSeries

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u
open MeasureTheory
open scoped ContDiff

namespace PositivePartition

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (dx : Measure E) [dx.IsAddHaarMeasure]

local notation "V" => (E →ₗ[ℝ] ℂ)

private theorem step {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (H : E) (β : V) (hr : (β H).re = 0) :
    ∫ X, (f X + Complex.I * fderiv ℝ f X H) * Complex.exp (β X) ∂dx =
      (1 + (β H).im : ℝ) * (∫ X, f X * Complex.exp (β X) ∂dx) := by
  let g := fun X => Complex.exp (β X)
  have hd : ContDiff ℝ ∞ (fun X => fderiv ℝ f X H) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hdc : HasCompactSupport (fun X => fderiv ℝ f X H) :=
    (hc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℂ => A H) rfl
  have hg : Continuous g := (β.continuous_of_finiteDimensional).cexp
  have hgd (X : E) : HasFDerivAt g (g X • β.toContinuousLinearMap) X :=
    (β.toContinuousLinearMap.hasFDerivAt).cexp
  have hgi : Integrable (fun X => f X * g X) dx :=
    (hf.continuous.mul hg).integrable_of_hasCompactSupport hc.mul_right
  have hdi : Integrable (fun X => fderiv ℝ f X H * g X) dx :=
    (hd.continuous.mul hg).integrable_of_hasCompactSupport hdc.mul_right
  have hge (X : E) : fderiv ℝ g X H = g X * β H := by rw [(hgd X).fderiv]; rfl
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hdi
    (by simp_rw [hge, ← mul_assoc]; exact hgi.mul_const (β H)) hgi
    (fun X _ => hf.differentiable (by simp) X) (fun X _ => (hgd X).differentiableAt)
  simp_rw [hge, ← mul_assoc] at hi
  rw [integral_mul_const] at hi
  have hb : (β H) = ((β H).im : ℂ) * Complex.I := by
    simpa [hr] using (Complex.re_add_im (β H)).symm
  change (∫ X, (f X + Complex.I * fderiv ℝ f X H) * g X ∂dx) = _
  simp_rw [add_mul, mul_assoc Complex.I]
  rw [integral_add hgi (hdi.const_mul _), integral_const_mul, ← neg_eq_iff_eq_neg.mpr hi,
    hb, Complex.ofReal_add, Complex.ofReal_one]
  change _ = _ * (∫ X, f X * g X ∂dx)
  ring_nf
  simp [Complex.I_sq]

private theorem decay (H : E) (n : ℕ) {f : E → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ β : V, (∀ X, (β X).re = 0) → 0 ≤ (β H).im →
      (1 + (β H).im) ^ n * ‖∫ X, f X * Complex.exp (β X) ∂dx‖ ≤ C := by
  induction n generalizing f with
  | zero =>
    refine ⟨∫ X, ‖f X‖ ∂dx, fun β hr _ => ?_⟩
    rw [pow_zero, one_mul]
    apply (norm_integral_le_integral_norm _).trans
    simp [Complex.norm_exp, hr]
  | succ n ih =>
    have hd : ContDiff ℝ ∞ (fun X => fderiv ℝ f X H) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have hdc : HasCompactSupport (fun X => fderiv ℝ f X H) :=
      (hc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℂ => A H) rfl
    obtain ⟨C, hC⟩ := ih (f := fun X => f X + Complex.I * fderiv ℝ f X H)
      (hf.add (contDiff_const.mul hd)) (hc.add (hdc.mul_left (f := fun _ => Complex.I)))
    refine ⟨C, fun β hr hp => ?_⟩
    specialize hC β hr hp
    rw [step dx hf hc H β (hr H), norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← mul_assoc, ← pow_succ] at hC
    exact hC

private abbrev Parts (S : Finset V) := {m : Multiset V // ∀ α ∈ m, α ∈ S}

private theorem summable_parts (S : Finset V) (T : E →ₗ[ℝ] E)
    (hr : ∀ α ∈ S, ∀ X, (α (T X)).re = 0) (hp : ∃ H, ∀ α ∈ S, 0 < (α (T H)).im)
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Summable (fun m : Parts S => ∫ X, f X * Complex.exp (m.val.sum (T X)) ∂dx) := by
  classical
  obtain ⟨H₀, h₀⟩ := hp
  have hH : ∃ H : E, ∀ α ∈ S, 1 ≤ (α (T H)).im := by
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨0, by simp [h]⟩
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image (fun α => (α (T H₀)).im) h
    refine ⟨(a (T H₀)).im⁻¹ • H₀, fun α hα => ?_⟩
    rw [map_smul, map_smul, Complex.smul_im, smul_eq_mul, ← div_eq_inv_mul]
    exact (one_le_div (h₀ a ha)).mpr (hmin α hα)
  obtain ⟨H, hH⟩ := hH
  let idx : Parts S → (S → ℕ) := fun m a => m.val.count a.val
  have hinj : Function.Injective idx := by
    intro m n e
    refine Subtype.ext (Multiset.ext.mpr fun a => ?_)
    by_cases h : a ∈ S
    · exact congrFun e ⟨a,h⟩
    · rw [Multiset.count_eq_zero_of_notMem (mt (m.property a) h),
        Multiset.count_eq_zero_of_notMem (mt (n.property a) h)]
  have hs := summable_fintype_nat_prod S (fun _ n => 1 / (1 + (n : ℝ)) ^ 2)
    (fun _ _ => by positivity) (fun _ => by
      simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
        (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^2) 1).mpr
          (Real.summable_one_div_nat_pow.mpr (by decide)))
  obtain ⟨C, hC⟩ := decay dx H (2 * S.card) hf hc
  apply Summable.of_norm_bounded ((hs.comp_injective hinj).mul_left C)
  intro m
  have haux (l : Multiset V) (hl : ∀ a ∈ l, a ∈ S) :
      (∀ X, (l.sum (T X)).re = 0) ∧ (l.card : ℝ) ≤ (l.sum (T H)).im := by
    induction l using Multiset.induction_on with
    | empty => simp
    | @cons a l ih =>
      obtain ⟨h₁,h₂⟩ := ih (fun b hb => hl b (Multiset.mem_cons_of_mem hb))
      have ha := hl a (by simp)
      constructor
      · intro X; simp [hr a ha, h₁]
      · rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.sum_cons,
          LinearMap.add_apply, Complex.add_im, add_comm _ (1 : ℝ)]
        exact add_le_add (hH a ha) h₂
  obtain ⟨h₁,h₂⟩ := haux m.val m.property
  have h₃ : 0 ≤ (m.val.sum (T H)).im := (Nat.cast_nonneg _).trans h₂
  specialize hC (m.val.sum.comp T) h₁ h₃
  simp only [Function.comp_apply, Finset.prod_div_distrib, Finset.prod_const_one, ← div_eq_mul_one_div]
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hC
  rw [pow_mul, ← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => ?_)
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add le_rfl (le_trans (Nat.cast_le.mpr (Multiset.count_le_card _ _)) h₂)

private theorem cancel (S : Finset V) (T : E →ₗ[ℝ] E)
    (hr : ∀ α ∈ S, ∀ X, (α (T X)).re = 0) (hp : ∃ H, ∀ α ∈ S, 0 < (α (T H)).im)
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    HasSum (fun m : Parts S => ∫ X, (f X * ∏ α ∈ S, (1 - Complex.exp (α (T X)))) *
      Complex.exp (m.val.sum (T X)) ∂dx) (∫ X, f X ∂dx) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let z : Parts (∅ : Finset V) := ⟨0, by simp⟩
    have he (m : Parts (∅ : Finset V)) : m = z := by
      refine Subtype.ext (Multiset.eq_zero_of_forall_notMem fun a h => ?_)
      exact Finset.notMem_empty a (m.property a h)
    let : Unique (Parts (∅ : Finset V)) := ⟨⟨z⟩, he⟩
    simpa [he default,z] using (hasSum_unique (f := fun m : Parts (∅ : Finset V) =>
      ∫ X, (f X * ∏ α ∈ (∅ : Finset V), (1 - Complex.exp (α (T X)))) *
        Complex.exp (m.val.sum (T X)) ∂dx))
  | @insert a S ha ih =>
    let U := insert a S
    let A : Set (Parts U) := {m | a ∈ m.val}
    let e : Parts U ≃ A := {
      toFun m := ⟨⟨a ::ₘ m.val, by
        intro b hb
        rcases Multiset.mem_cons.mp hb with rfl | hb
        · exact Finset.mem_insert_self _ _
        · exact m.property b hb⟩, Multiset.mem_cons_self _ _⟩
      invFun m := ⟨m.val.val.erase a, fun b hb => m.val.property b (Multiset.mem_of_mem_erase hb)⟩
      left_inv m := Subtype.ext (Multiset.erase_cons_head _ _)
      right_inv m := Subtype.ext (Subtype.ext (Multiset.cons_erase m.property)) }
    let d : Parts S ≃ (Aᶜ : Set (Parts U)) := {
      toFun m := ⟨⟨m.val, fun b hb => Finset.mem_insert_of_mem (m.property b hb)⟩,
        fun h => ha (m.property a h)⟩
      invFun m := ⟨m.val.val, fun b hb => (Finset.mem_insert.mp (m.val.property b hb)).resolve_left
        (fun h => m.property (show a ∈ m.val.val from h ▸ hb))⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    let g := fun X => f X * ∏ α ∈ S, (1 - Complex.exp (α (T X)))
    have hg : ContDiff ℝ ∞ g := by
      refine hf.mul (contDiff_prod (f := fun α : V => fun X => 1 - Complex.exp (α (T X))) ?_)
      exact fun α _ => contDiff_const.sub ((α.comp T).toContinuousLinearMap.contDiff.cexp)
    have hgc : HasCompactSupport g := hc.mul_right
    let b := fun m : Parts U => ∫ X, g X * Complex.exp (m.val.sum (T X)) ∂dx
    have hb : Summable b := summable_parts dx U T hr hp hg hgc
    have hi (m : Parts U) : Integrable (fun X => g X * Complex.exp (m.val.sum (T X))) dx :=
      (hg.continuous.mul (m.val.sum.comp T).continuous_of_finiteDimensional.cexp).integrable_of_hasCompactSupport
        hgc.mul_right
    obtain ⟨H,hH⟩ := hp
    specialize ih (fun α h => hr α (Finset.mem_insert_of_mem h))
      ⟨H, fun α h => hH α (Finset.mem_insert_of_mem h)⟩
    have hd : HasSum (fun m : Parts U => b m - b (e m).val) (∫ X, f X ∂dx) := by
      have hs := hb.sub ((hb.subtype A).comp_injective e.injective)
      refine hs.hasSum_iff.mpr ?_
      rw [hb.tsum_sub ((hb.subtype A).comp_injective e.injective)]
      change (∑' m : Parts U, b m) - (∑' m : Parts U, b (e m).val) = _
      rw [e.tsum_eq (fun m => b m.val)]
      have hsplit : (∑' m : A, b m.val) + (∑' m : (Aᶜ : Set (Parts U)), b m.val) = ∑' m, b m :=
        (hb.subtype A).tsum_add_tsum_compl (hb.subtype Aᶜ)
      rw [← hsplit, add_sub_cancel_left, ← d.tsum_eq (fun m => b m.val)]
      exact ih.tsum_eq
    refine hd.congr_fun (fun m => ?_)
    dsimp only [b]
    rw [← integral_sub (hi m) (hi (e m).val)]
    apply integral_congr_ae
    filter_upwards with X
    simp only [e, Equiv.coe_fn_mk, Multiset.sum_cons, LinearMap.add_apply,
      Complex.exp_add, Finset.prod_insert ha, g]
    ring

end PositivePartition

open PositivePartition in
theorem positivePartitionCancellation (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    PositivePartitionCancellationStatement E := by
  intro dx hdx S T hr hp f hf hc
  have h := (cancel dx S T hr hp hf hc).tsum_fiberwise (fun m => m.val.sum)
  refine h.congr_fun (fun β => ?_)
  let F := (fun m : Parts S => m.val.sum) ⁻¹' ({β} : Set (E →ₗ[ℝ] ℂ))
  let b := fun γ : E →ₗ[ℝ] ℂ => ∫ X, (f X * ∏ α ∈ S, (1 - Complex.exp (α (T X)))) *
    Complex.exp (γ (T X)) ∂dx
  symm
  change (∑' m : F, b m.val.val.sum) = _
  have he (m : F) : m.val.val.sum = β := m.property
  simp_rw [he]
  have e : F ≃ {m : Multiset (E →ₗ[ℝ] ℂ) // (∀ α ∈ m, α ∈ S) ∧ m.sum = β} :=
    Equiv.subtypeSubtypeEquivSubtypeInter (fun m : Multiset (E →ₗ[ℝ] ℂ) => ∀ α ∈ m, α ∈ S) (fun m => m.sum = β)
  rw [tsum_const, nsmul_eq_mul, Nat.card_congr e]

end Langlands.RealReductive
