import Langlands.Endoscopy.Cover.SectionTwist
import Langlands.Endoscopy.Cover.CoveredLGroupProof

/-! # Section coordinates on the central twist -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open scoped SemidirectProduct
open CoveredLGroup _root_.Topology

namespace SectionTwist

universe u

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type*} [Group W] [TopologicalSpace W]
  {H : Type*} [Group H] [TopologicalSpace H]
  {E : Type*} [Group E] [TopologicalSpace E]
  {υ : Representation ℤ Γ M} {q : W →ₜ* Γ} {θ : W →* MulAut H}

private theorem semidirect [IsTopologicalGroup W] [IsTopologicalGroup H]
    (ha : Continuous (fun a : W × H => θ a.1 a.2)) : IsTopologicalGroup (H ⋊[θ] W) where
  continuous_mul := by
    have hl := SemidirectProduct.continuous_left θ
    have hr := SemidirectProduct.continuous_right θ
    change Continuous ((SemidirectProduct.homeomorphProd θ).symm ∘
      fun p : (H ⋊[θ] W) × (H ⋊[θ] W) =>
        (p.1.left * θ p.1.right p.2.left, p.1.right * p.2.right))
    exact (SemidirectProduct.homeomorphProd θ).symm.continuous.comp
      (((hl.comp continuous_fst).mul (ha.comp ((hr.comp continuous_fst).prodMk
        (hl.comp continuous_snd)))).prodMk ((hr.comp continuous_fst).mul (hr.comp continuous_snd)))
  continuous_inv := by
    have hl := SemidirectProduct.continuous_left θ
    have hr := SemidirectProduct.continuous_right θ
    change Continuous ((SemidirectProduct.homeomorphProd θ).symm ∘
      fun p : H ⋊[θ] W => (θ p.right⁻¹ p.left⁻¹, p.right⁻¹))
    exact (SemidirectProduct.homeomorphProd θ).symm.continuous.comp
      ((ha.comp (hr.inv.prodMk hl.inv)).prodMk hr.inv)

private theorem exact_row [T1Space W] (θ : W →* MulAut H) :
    TopologicalGroup.IsSES (splitDualRow θ).inl (splitDualRow θ).rightHom where
  isClosedEmbedding := by
    refine ⟨(SemidirectProduct.homeomorphProd θ).symm.isEmbedding.comp
      (isEmbedding_prodMkLeft (1 : W)), ?_⟩
    change IsClosed (↑((splitDualRow θ).inl.range) : Set (H ⋊[θ] W))
    rw [GroupExtension.range_inl_eq_ker_rightHom]
    exact isClosed_singleton.preimage (SemidirectProduct.continuous_right θ)
  isOpenQuotientMap := isOpenQuotientMap_snd.comp (SemidirectProduct.homeomorphProd θ).isOpenQuotientMap
  mulExact := MonoidHom.mulExact_iff.mpr (splitDualRow θ).range_inl_eq_ker_rightHom.symm

omit [TopologicalSpace Γ] in
private theorem commutes (j : AnalyticDual υ →ₜ* H)
    (hj : j.toMonoidHom.range = Subgroup.center H) (h : H) (z : AnalyticDual υ) :
    h * j z = j z * h := by
  have hz : j z ∈ Subgroup.center H := hj ▸ (show j z ∈ j.toMonoidHom.range from ⟨z,rfl⟩)
  exact Subgroup.mem_center_iff.mp hz h

private def ordinary [T1Space W] (q : W →ₜ* Γ) (θ : W →* MulAut H)
    (j : AnalyticDual υ →ₜ* H) (he : IsEmbedding j) (hj : j.toMonoidHom.range = Subgroup.center H)
    (ha : ∀ w z, θ w (j z) = j (q w • z)) : DualExtension υ q (splitDualRow θ) where
  exact := exact_row θ
  splitting := ⟨SemidirectProduct.inr, (SemidirectProduct.homeomorphProd θ).symm.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  proj_split _ := rfl
  center := j
  embedding := he
  range_center := hj
  action e z := by
    apply SemidirectProduct.ext
    · change e.left * θ e.right (j z) = j (q e.right • z) * θ 1 e.left
      rw [ha, map_one, MulAut.one_apply, commutes j hj]
    · exact (mul_one e.right).trans (one_mul _).symm

variable {A : DualExtension υ q (splitDualRow θ)} {t : TwoCocycle υ}
  {S : GroupExtension H E W} {p : S.Section}

private theorem formula_mul (hp : HasSectionFactor A t p) (x y : CoveredLGroup A t) :
    S.inl (x*y).val.left * p (x*y).val.right =
      S.inl x.val.left * p x.val.right * (S.inl y.val.left * p y.val.right) := by
  have h (w : W) (h : H) : p w * S.inl h = S.inl (θ w h) * p w := by
    rw [← hp.2.1, S.inl_conjAct_comm, inv_mul_cancel_right]
  let w := x.val.right
  let v := y.val.right
  let a := x.val.left
  let b := y.val.left
  change S.inl (A.center (factor q t w v) * θ 1 (a * θ w b)) * p (1 * (w*v)) =
    S.inl a * p w * (S.inl b * p v)
  rw [map_one, MulAut.one_apply, one_mul, ← commutes A.center A.range_center,
    map_mul, map_mul, mul_assoc (S.inl a) (p w), ← mul_assoc (p w), h,
    mul_assoc (S.inl (θ w b)), hp.2.2]
  simp only [mul_assoc]

omit [TopologicalSpace W] [TopologicalSpace H] [TopologicalSpace E] in
private theorem component (p : S.Section) (e : E) :
    ∃ h, S.inl h = e * (p (S.rightHom e))⁻¹ := by
  change _ ∈ S.inl.range
  rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  simp

private theorem unique_equiv [IsTopologicalGroup E] (hi : IsEmbedding S.inl)
    (hr : Continuous S.rightHom) (hp : HasSectionFactor A t p) :
    ∃! e : CoveredLGroup A t ≃ₜ* E, RealizesSection p e := by
  choose d hd using component p
  have hdc : Continuous d := hi.isInducing.continuous_iff.mpr (by
    rw [show S.inl ∘ d = fun e => e * (p (S.rightHom e))⁻¹ from funext hd]
    exact continuous_id.mul (hp.1.comp hr).inv)
  have hl := (SemidirectProduct.continuous_left θ).comp (continuous_val A t)
  have hr' := (SemidirectProduct.continuous_right θ).comp (continuous_val A t)
  let e : CoveredLGroup A t ≃ₜ* E := {
    toFun x := S.inl x.val.left * p x.val.right
    invFun y := ⟨⟨d y, S.rightHom y⟩⟩
    map_mul' := formula_mul hp
    left_inv := by
      intro x
      have h : S.rightHom (S.inl x.val.left * p x.val.right) = x.val.right := by simp
      apply CoveredLGroup.ext
      apply SemidirectProduct.ext
      · change d (S.inl x.val.left * p x.val.right) = x.val.left
        apply S.inl_injective
        rw [hd, h, mul_inv_cancel_right]
      · exact h
    right_inv := by
      intro y
      change S.inl (d y) * p (S.rightHom y) = y
      rw [hd, inv_mul_cancel_right]
    continuous_toFun := (hi.continuous.comp hl).mul (hp.1.comp hr')
    continuous_invFun := (forget A t).symm.continuous.comp
      ((SemidirectProduct.homeomorphProd θ).symm.continuous.comp (hdc.prodMk hr)) }
  refine ⟨e, fun _ => rfl, ?_⟩
  intro a ha
  exact ContinuousMulEquiv.ext ha

private theorem change (ht : Law A t) {e : CoveredLGroup A t ≃ₜ* E} (he : RealizesSection p e)
    {t' : TwoCocycle υ} {p' : S.Section} {e' : CoveredLGroup A t' ≃ₜ* E}
    (he' : RealizesSection p' e') {c : C(W, AnalyticDual υ)} (hc : IsTransition q t t' c)
    (h : ∀ w, p w = S.inl (A.center (c w)) * p' w) :
    ∃! T : CoveredLGroup A t ≃ₜ* CoveredLGroup A t',
      (∀ x, (T x).val = κ A (c (projection A t x)) * x.val) ∧ ∀ x, e' (T x) = e x := by
  obtain ⟨T, ⟨hT, _, _⟩, _⟩ := ht.2.2.2.2.2 t' c hc
  refine ⟨T, ⟨hT, ?_⟩, ?_⟩
  · intro x
    rw [he', hT, he, h]
    change S.inl (A.center (c x.val.right) * θ 1 x.val.left) * p' (1 * x.val.right) = _
    rw [map_one, MulAut.one_apply, one_mul, ← commutes A.center A.range_center, map_mul,
      mul_assoc]
  · rintro T' ⟨hT', _⟩
    exact ContinuousMulEquiv.ext fun x => CoveredLGroup.ext ((hT' x).trans (hT x).symm)

private theorem on_kernel (hp : HasSectionFactor A t p) {e : CoveredLGroup A t ≃ₜ* E}
    (he : RealizesSection p e) (a : H) : e (inl A t a) = S.inl a := by
  have h := hp.2.2 1 1
  rw [factor_one, map_one A.center, map_one S.inl, one_mul (1 : W)] at h
  have h1 : p 1 = 1 := mul_right_cancel h
  rw [he]
  change S.inl a * p 1 = S.inl a
  rw [h1, mul_one]

end SectionTwist

open SectionTwist

/-- The semidirect L-group and the realization of its central twists by
sections, with the compatibility under change of lift. -/
theorem sectionTwist : SectionTwistStatement := by
  intro Γ M _ _ _ W _ _ _ _ H _ _ _ υ q θ j ha he hj hθ
  let ht := semidirect ha
  let A := ordinary q θ j he hj hθ
  refine ⟨ht, A, rfl, fun _ => rfl, fun t => law A t, ?_⟩
  intro E _ _ _ S hi hr t p hp
  refine ⟨unique_equiv hi hr hp, ?_⟩
  intro e h
  refine ⟨on_kernel hp h, ?_, ?_, ?_⟩
  · intro w
    rw [h]
    change S.inl 1 * p w = p w
    rw [map_one, one_mul]
  · intro x
    rw [h, map_mul, S.rightHom_inl, one_mul, p.rightHom_section]
    rfl
  · intro t' p' e' he' c hc hpp
    exact SectionTwist.change (law A t) h he' hc hpp

end Langlands.Endoscopy.Cover
