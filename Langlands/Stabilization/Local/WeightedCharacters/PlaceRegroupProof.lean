import Langlands.Stabilization.Local.WeightedCharacters.PlaceRegroup
import Langlands.Stabilization.Local.WeightedCharacters.PlaceCharacterProof
import Langlands.Stabilization.Local.WeightedCharacters.LeviTriangleProof
import Langlands.LinearAlgebra.GMFamilyRootRestriction

/-! # Regrouping local descents at the localizations of the global Levi -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open GMFamily MeasureTheory Classical Finset

universe u v w k r i b t x a c e n

namespace PlaceRefinement

variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma swap (A B C : Submodule ℝ E) : measureFactor A B C = measureFactor B A C := by
  unfold measureFactor
  rw [add_comm, RootRestriction.gramVolume_sum_swap]

private def vol (A B : Submodule ℝ E) := measureFactor A B (A ⊔ B)

private lemma symmetry (A B : Submodule ℝ E) : vol A B = vol B A := by
  rw [vol, vol, swap, sup_comm]

private lemma assoc (A B C : Submodule ℝ E) :
    vol A B * vol (A ⊔ B) C = vol B C * vol A (B ⊔ C) :=
  LeviTriangle.volume_assoc A B C

private lemma orthogonal_one {A B : Submodule ℝ E} (h : B ≤ Aᗮ) : vol A B = 1 :=
  LeviTriangle.volume_orthogonal h

private lemma blocks (A B C D : Submodule ℝ E) (ho : B ⊔ D ≤ (A ⊔ C)ᗮ) :
    vol (A ⊔ B) (C ⊔ D) = vol A C * vol B D := by
  have h₁ : B ≤ Aᗮ := le_sup_left.trans (ho.trans (Submodule.orthogonal_le le_sup_left))
  have h₂ : D ≤ Cᗮ := le_sup_right.trans (ho.trans (Submodule.orthogonal_le le_sup_right))
  calc
    _ = vol A B * vol C D * vol (A ⊔ B) (C ⊔ D) := by
      rw [orthogonal_one h₁, orthogonal_one h₂, one_mul, one_mul]
    _ = vol A C * vol B D * vol (A ⊔ C) (B ⊔ D) := by
      rw [mul_assoc, ← assoc, ← mul_assoc, assoc, symmetry B C, sup_comm B C,
        ← assoc A C B, sup_right_comm A B C, mul_assoc, assoc, ← mul_assoc]
    _ = _ := by rw [orthogonal_one ho, mul_one]

private lemma orthogonal_prod {ι : Type t} [Fintype ι] (A B : ι → Submodule ℝ E)
    (ho : ∀ v w, v ≠ w → A w ⊔ B w ≤ (A v ⊔ B v)ᗮ) :
    ∏ v, vol (A v) (B v) = vol (⨆ v, A v) (⨆ v, B v) := by
  have aux (s : Finset ι) : ∏ v ∈ s, vol (A v) (B v) = vol (s.sup A) (s.sup B) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [prod_empty, sup_empty, sup_empty, orthogonal_one bot_le]
    | @insert v s hv ih =>
      rw [prod_insert hv, ih, sup_insert, sup_insert, blocks]
      rw [← Finset.sup_sup, Finset.sup_le_iff]
      exact fun w hw => ho v w (fun e => hv (e ▸ hw))
  simpa [Finset.sup_eq_iSup] using aux univ

variable {Γ : Type c} [PartialOrder Γ] {ι : Type t} [Fintype ι] {Λ : ι → Type x}
  [∀ v, SemilatticeSup (Λ v)] {P : PlaceSpaces Γ (∀ v, Λ v) E}
  {m : ∀ v, Λ v} (R : PlaceRefinement P m)

include R in
omit [FiniteDimensional ℝ E] [Fintype ι] in
private lemma space_join (l : ∀ v, Λ v) : P.V (m ⊔ l) = P.V m ⊔ P.V l := by
  simp only [R.total, Pi.sup_apply, R.join, iSup_sup_eq]

include R in
omit [FiniteDimensional ℝ E] [Fintype ι] in
private lemma lift_join (l : ∀ v, Λ v) : P.lift (m ⊔ l) = P.lift l := by
  apply R.distinct
  rw [P.span, P.span, R.space_join, ← sup_assoc, sup_eq_left.mpr R.below]

private lemma inner_prod (l : ∀ v, Λ v) :
    ∏ v, LeviTriangle.d (R.B v) ((m ⊔ l) v) (m v) (l v) = vol (P.V m) (P.V l) := by
  simp only [LeviTriangle.d, Pi.sup_apply, ite_true, R.join, R.total]
  apply orthogonal_prod (fun v => R.B v (m v)) (fun v => R.B v (l v))
  intro v w h
  rw [← R.join, ← R.join]
  exact R.orthogonal _ _ h _ _

private lemma coeff (g : Γ) (p l : ∀ v, Λ v) :
    outer P m g p * (∏ v, LeviTriangle.d (R.B v) (p v) (m v) (l v)) =
      if p = m ⊔ l then P.d g l else 0 := by
  by_cases h : p = m ⊔ l
  · subst p
    rw [ite_eq_left rfl, R.inner_prod, outer, R.lift_join, PlaceSpaces.d]
    by_cases hg : P.lift l = g
    · subst g
      rw [ite_eq_left ⟨le_sup_left, rfl⟩, ite_eq_left rfl, R.space_join, P.span, vol, mul_comm,
        swap (P.V m), swap (_ ⊓ P.U), swap P.U, sup_comm (P.V m) (P.V l),
        sup_comm P.U (P.V l)]
      exact LeviTriangle.relative_volume _ _ _ R.below
    · simp [hg]
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    change p v ≠ m v ⊔ l v at hv
    rw [prod_eq_zero (mem_univ v) (by rw [LeviTriangle.d, ite_eq_right (Ne.symm hv)]), mul_zero]

private lemma coeff_sum (g : Γ) [∀ v, Fintype (Λ v)] (l : ∀ v, Λ v) :
    (∑ p, outer P m g p * ∏ v, LeviTriangle.d (R.B v) (p v) (m v) (l v)) = P.d g l := by
  simp_rw [R.coeff]
  simp

variable [∀ v, Fintype (Λ v)] {W : Type k} [Group W] [TopologicalSpace W]
    {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]
    {Y : ι → Type b} {g : Γ} (D : PlaceCharacter.{u,v,w,k,r,i,b,t,x} W V Y (P.d g))
    {H : Type a} [MeasurableSpace H] (μ : Measure H) (f : D.A.Q) (z : D.Input)

private lemma refine_integral (hz : D.Factors f z) (ht : D.Compatible f)
    (height : H → ∀ v, Y v) (hc : D.Converges μ height f) :
    (∀ p, outer P m g p ≠ 0 → Integrable (fun h =>
      ∏ v, R.localSum D z v (p v) (height h v)) μ) ∧
    D.endoscopic μ height f = ∑ p, (outer P m g p : ℂ) * ∫ h,
      ∏ v, R.localSum D z v (p v) (height h v) ∂μ := by
  obtain ⟨hi, he, _⟩ := (placeCharacter D μ height).2.2 f z hz ht hc
  let d := fun p l : ∀ v, Λ v => ∏ v, LeviTriangle.d (R.B v) (p v) (m v) (l v)
  let F := fun (l : ∀ v, Λ v) (h : H) =>
    ∏ v, (D.localAt v (l v)).endoscopic (z v (l v)) (height h v)
  let G := fun (p : ∀ v, Λ v) (h : H) => ∏ v, R.localSum D z v (p v) (height h v)
  have expand (p : ∀ v, Λ v) : G p = fun h => ∑ l, (d p l : ℂ) * F l h := by
    funext h
    simp only [G, localSum, Fintype.prod_sum, prod_mul_distrib, F, d, Complex.ofReal_prod]
  have good (p : ∀ v, Λ v) (hp : outer P m g p ≠ 0) (l : ∀ v, Λ v) (_ : l ∈ univ) :
      Integrable (fun h => (d p l : ℂ) * F l h) μ := by
    by_cases hd : d p l = 0
    · simp [hd]
    have hne : P.d g l ≠ 0 := by
      intro h
      apply mul_ne_zero hp hd
      dsimp only [d]
      rw [R.coeff, h, ite_self]
    exact (hi l hne).const_mul _
  have eval (p : ∀ v, Λ v) : (outer P m g p : ℂ) * ∫ h, G p h ∂μ =
      ∑ l, ((outer P m g p * d p l : ℝ) : ℂ) * ∫ h, F l h ∂μ := by
    by_cases hp : outer P m g p = 0
    · simp [hp]
    rw [expand, integral_finsetSum univ (good p hp)]
    simp only [integral_const_mul, mul_sum, Complex.ofReal_mul, mul_assoc]
  constructor
  · intro p hp
    change Integrable (G p) μ
    rw [expand]
    exact integrable_finsetSum univ (good p hp)
  · rw [he, PlaceCharacter.split]
    change (∑ l, (P.d g l : ℂ) * ∫ h, F l h ∂μ) =
      ∑ p, (outer P m g p : ℂ) * ∫ h, G p h ∂μ
    simp_rw [eval]
    rw [sum_comm (f := fun p l => ((outer P m g p * d p l : ℝ) : ℂ) * ∫ h, F l h ∂μ)]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_mul, ← Complex.ofReal_sum, ← R.coeff_sum g l]

section Fibre

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₂]

private lemma nonnegative_fibre {F : α × β → ℝ} (h : Integrable F (μ₁.prod μ₂))
    (hp : ∀ z, 0 ≤ F z) :
    ∫ z, F z ∂μ₁.prod μ₂ = ∫ x, ∫ y, F (x, y) ∂μ₂ ∂μ₁ := by
  have hl : 0 ≤ᵐ[μ₁.prod μ₂] F := Filter.Eventually.of_forall hp
  have hr : 0 ≤ᵐ[μ₁] (fun x => ∫ y, F (x, y) ∂μ₂) :=
    Filter.Eventually.of_forall fun x => integral_nonneg fun y => hp (x, y)
  rw [integral_eq_lintegral_of_nonneg_ae hl h.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hr h.integral_prod_left.aestronglyMeasurable,
    lintegral_prod _ h.aemeasurable.ennreal_ofReal]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [((integrable_prod_iff h.aestronglyMeasurable).mp h).1] with x hx
  exact (ofReal_integral_eq_lintegral_ofReal hx
    (Filter.Eventually.of_forall fun y => hp (x, y))).symm

private lemma real_fibre {F : α × β → ℝ} (h : Integrable F (μ₁.prod μ₂)) :
    ∫ z, F z ∂μ₁.prod μ₂ = ∫ x, ∫ y, F (x, y) ∂μ₂ ∂μ₁ := by
  have he (z : α × β) : max (F z) 0 - max (-F z) 0 = F z := by
    rcases le_total (F z) 0 with hz | hz
    · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz), zero_sub, neg_neg]
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
  calc
    _ = ∫ z, max (F z) 0 - max (-F z) 0 ∂μ₁.prod μ₂ := by simp_rw [he]
    _ = _ := by
      rw [integral_sub h.pos_part h.neg_part,
        nonnegative_fibre h.pos_part (fun _ => le_max_right _ _),
        nonnegative_fibre h.neg_part (fun _ => le_max_right _ _),
        ← integral_sub h.pos_part.integral_prod_left h.neg_part.integral_prod_left]
      apply integral_congr_ae
      filter_upwards [((integrable_prod_iff h.aestronglyMeasurable).mp h).1] with x hx
      rw [← integral_sub hx.pos_part hx.neg_part]
      simp_rw [he]

private lemma complex_fibre {F : α × β → ℂ} (h : Integrable F (μ₁.prod μ₂)) :
    ∫ z, F z ∂μ₁.prod μ₂ = ∫ x, ∫ y, F (x, y) ∂μ₂ ∂μ₁ := by
  have hs := ((integrable_prod_iff h.aestronglyMeasurable).mp h).1
  apply Complex.ext
  · change @RCLike.re ℂ _ _ = @RCLike.re ℂ _ _
    rw [← integral_re h, ← integral_re h.integral_prod_left, real_fibre h.re]
    exact integral_congr_ae (hs.mono fun _ hx => integral_re hx)
  · change @RCLike.im ℂ _ _ = @RCLike.im ℂ _ _
    rw [← integral_im h, ← integral_im h.integral_prod_left, real_fibre h.im]
    exact integral_congr_ae (hs.mono fun _ hx => integral_im hx)

end Fibre

end PlaceRefinement

open PlaceRefinement

theorem placeRegroup : PlaceRegroupStatement.{u,v,w,k,r,i,b,t,x,a,c,e,n} := by
  intro Γ _ E _ _ _ ι _ Λ _ _ P m R g
  refine ⟨R.coeff g, R.coeff_sum g, ?_⟩
  intro W _ _ V _ _ Y D H _ μ f z hz ht
  refine ⟨R.refine_integral D μ f z hz ht, ?_⟩
  intro T _ ν _ y ρ height hc
  obtain ⟨hi, he⟩ := R.refine_integral D ρ f z hz ht height hc
  rw [he]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : outer P m g p = 0
  · simp [hp]
  rw [complex_fibre (hi p hp)]
  congr 1
  apply integral_congr_ae
  filter_upwards with h
  exact integral_fintype_prod_eq_prod (fun v s => R.localSum D z v (p v) (y h v s))

end Langlands.Stabilization.Local.WeightedCharacters
