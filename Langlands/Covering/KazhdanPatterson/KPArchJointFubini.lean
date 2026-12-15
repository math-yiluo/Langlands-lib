import Langlands.Covering.KazhdanPatterson.KPArchJointTransfer

/-! # Replacing weighted substitutions one place at a time -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical
namespace Langlands.KazhdanPatterson.KPArchRadial
open _root_.MeasureTheory Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : ι → Type*}
  [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]

private local instance uniqueEq (i : ι) : Unique {j : ι // j = i} where
  default := ⟨i,rfl⟩
  uniq j := Subtype.ext j.property

private theorem integral_eq_of_update [∀ i, Nonempty (X i)] (i : ι)
    {f g : (∀ j, X j) → ℂ} (hf : Integrable f (Measure.pi μ)) (hg : Integrable g (Measure.pi μ))
    (he : ∀ x, (∫ y, f (update x i y) ∂μ i) = ∫ y, g (update x i y) ∂μ i) :
    (∫ x, f x ∂Measure.pi μ) = ∫ x, g x ∂Measure.pi μ := by
  let e : (∀ j, X j) ≃ᵐ X i × (∀ j : {j : ι // j ≠ i}, X j.val) :=
    (MeasurableEquiv.piEquivPiSubtypeProd X (fun j => j = i)).trans
      ((MeasurableEquiv.piUnique (fun j : {j : ι // j = i} => X j.val)).prodCongr
        (MeasurableEquiv.refl _))
  let ν := Measure.pi fun j : {j : ι // j ≠ i} => μ j.val
  have hm : MeasurePreserving e (Measure.pi μ) ((μ i).prod ν) := by
    let μ₁ (j : {j : ι // j = i}) := μ j.val
    have hπ := congrArg (fun inst : Fintype {j : ι // j = i} => @Measure.pi _ _ inst _ μ₁)
      (Subsingleton.elim (Fintype.subtypeEq i) (Subtype.fintype fun j => j = i))
    have hs := measurePreserving_piEquivPiSubtypeProd μ (fun j => j = i)
    rw [← hπ] at hs
    exact (MeasurePreserving.prod (measurePreserving_piUnique μ₁) (MeasurePreserving.id ν)).comp hs
  have h := hm.symm e
  rw [← h.integral_comp' f, ← h.integral_comp' g,
    integral_prod_symm (fun z => f (e.symm z)) (h.integrable_comp_of_integrable hf),
    integral_prod_symm (fun z => g (e.symm z)) (h.integrable_comp_of_integrable hg)]
  apply integral_congr_ae
  filter_upwards with z
  let x := e.symm (Classical.arbitrary (X i),z)
  have hx : (e x).2 = z := by simp [x]
  have hu (y : X i) : e.symm (y,z) = update x i y := by
    apply e.injective
    rw [e.apply_symm_apply]
    refine Prod.ext (update_self i y x).symm ?_
    rw [← hx]
    funext j
    exact (update_of_ne j.property y x).symm
  simpa only [Function.comp_apply, hu] using he x

/-- The joint evaluation of a function after coordinate substitutions with local weights. -/
def weightedEval (p : ∀ i, X i → Y i) (w : ∀ i, X i → ℂ) (f : (∀ i, Y i) → ℂ)
    (x : ∀ i, X i) : ℂ := (∏ i, w i (x i)) * f fun i => p i (x i)

omit [∀ i, MeasurableSpace (X i)] in
private theorem weightedEval_update (p : ∀ i, X i → Y i) (w : ∀ i, X i → ℂ)
    (f : (∀ i, Y i) → ℂ) (x : ∀ i, X i) (i : ι) (y : X i) :
    weightedEval p w f (update x i y) = (∏ j ∈ Finset.univ.erase i, w j (x j)) *
      (w i y * f (update (fun j => p j (x j)) i (p i y))) := by
  have h : (fun j => p j (update x i y j)) = update (fun j => p j (x j)) i (p i y) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  rw [weightedEval, h, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self, ← mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

variable [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
  [∀ i, T2Space (X i)] [BorelSpace (∀ i, X i)] [IsFiniteMeasureOnCompacts (Measure.pi μ)]

omit [DecidableEq ι] [∀ i, SigmaFinite (μ i)] in
theorem integrable_weightedEval {p : ∀ i, X i → Y i} {w : ∀ i, X i → ℂ}
    {f : (∀ i, Y i) → ℂ} (hp : ∀ i, IsProperMap (p i)) (hw : ∀ i, Continuous (w i))
    (hf : Continuous f) (hs : HasCompactSupport f) : Integrable (weightedEval p w f) (Measure.pi μ) := by
  have h := IsProperMap.pi_map hp
  have hc : Continuous (weightedEval p w f) :=
    (continuous_finsetProd _ fun i _ => (hw i).comp (continuous_apply i)).mul (hf.comp h.continuous)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (h.isCompact_preimage hs.isCompact)
  intro x hx
  exact subset_tsupport f fun he => hx (mul_eq_zero_of_right _ he)

/-- Equality of all the single-coordinate weighted integrals implies the joint identity. -/
theorem integral_weightedEval_eq [∀ i, Nonempty (X i)]
    {p q : ∀ i, X i → Y i} {w u : ∀ i, X i → ℂ} {f : (∀ i, Y i) → ℂ}
    (hp : ∀ i, IsProperMap (p i)) (hq : ∀ i, IsProperMap (q i))
    (hw : ∀ i, Continuous (w i)) (hu : ∀ i, Continuous (u i))
    (hf : Continuous f) (hs : HasCompactSupport f)
    (he : ∀ (i : ι) (a : ∀ j, Y j),
      (∫ y, w i y * f (update a i (p i y)) ∂μ i) = ∫ y, u i y * f (update a i (q i y)) ∂μ i) :
    (∫ x, weightedEval p w f x ∂Measure.pi μ) = ∫ x, weightedEval q u f x ∂Measure.pi μ := by
  let P (s : Finset ι) (i : ι) := if i ∈ s then q i else p i
  let W (s : Finset ι) (i : ι) := if i ∈ s then u i else w i
  have hint (s : Finset ι) : Integrable (weightedEval (P s) (W s) f) (Measure.pi μ) := by
    refine integrable_weightedEval μ (fun i => ?_) (fun i => ?_) hf hs
    · unfold P; split <;> [exact hq i; exact hp i]
    · unfold W; split <;> [exact hu i; exact hw i]
  have h (s : Finset ι) : (∫ x, weightedEval p w f x ∂Measure.pi μ) =
      ∫ x, weightedEval (P s) (W s) f x ∂Measure.pi μ := by
    induction s using Finset.induction_on with
    | empty => simp [P, W]
    | @insert i s hi ih =>
      refine ih.trans (integral_eq_of_update μ i (hint s) (hint (insert i s)) ?_)
      intro x
      have hW : (∏ j ∈ Finset.univ.erase i, W (insert i s) j (x j)) =
          ∏ j ∈ Finset.univ.erase i, W s j (x j) := by
        exact Finset.prod_congr rfl fun j hj => by simp [W, Finset.ne_of_mem_erase hj]
      have hP (y : Y i) : update (fun j => P (insert i s) j (x j)) i y =
          update (fun j => P s j (x j)) i y := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        · simp [hj, P]
      simp only [weightedEval_update, hW, hP, integral_const_mul]
      rw [show W s i = w i by simp [W,hi], show P s i = p i by simp [P,hi],
        show W (insert i s) i = u i by simp [W], show P (insert i s) i = q i by simp [P], he i]
  simpa [P, W] using h Finset.univ

end Langlands.KazhdanPatterson.KPArchRadial
