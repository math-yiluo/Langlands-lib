import Langlands.Stabilization.Local.WeightedPadic.WallRegularRatio
import Langlands.Stabilization.Local.WeightedPadic.GalleryDenominator

/-! # A common factor for every outward crossing of one wall -/

noncomputable section
open Classical Polynomial
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic.ChamberScalar
open Spectral GMFamily Wall RationalChambers

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {P Q T : ↥(parabolics R a)} {v : a} {β : B}
  {e : E ≃ₗ[ℝ] a} {S : Set (RealTorus Λ)} {b : ↥(parabolics R a) → RealTorus Λ → ℂ}

theorem root_mem (P : ↥(parabolics R a)) : P.val ⊆ R :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp P.prop).1

private theorem mem_iff_pos (hβ : β ∈ R) {c : ℝ} (he : restrictedRoot a β = c • v)
    (hv : v ∈ simpleRoots a P.val) : β ∈ P.val ↔ 0 < c := by
  obtain ⟨y,hy,hp⟩ := mem_parabolics_iff.mp P.prop
  let x : a := ⟨y,hy.1⟩
  have hx := simpleRoot_pos (h := x) (hp ▸ hv)
  rw [hp,mem_posSet,and_iff_right hβ,← inner_restrictedRoot_subtype a β x,he,
    real_inner_smul_left,mul_pos_iff_of_pos_right hx]

theorem changed (hv : IsAdjacentAlong R a P.val Q.val v) (h : β ∈ Q.val \ P.val) :
    ∃ c : ℝ, 0 < c ∧ restrictedRoot a β = c • -v := by
  obtain ⟨hq,hp⟩ := Finset.mem_sdiff.mp h
  have hr := root_mem Q hq
  have hm : ∃ c : ℝ, restrictedRoot a β = c • -v := by
    by_contra! hn
    exact hp ((hv.symm.2.2 β hr hn).mp hq)
  obtain ⟨c,hc⟩ := hm
  exact ⟨c,(mem_iff_pos (P := Q) hr hc hv.2.1).mp hq,hc⟩

private theorem off_line (hv : IsAdjacentAlong R a P.val Q.val v) (hβ : β ∈ R)
    (hs : β ∈ P.val ↔ β ∈ Q.val) {x : Λ} (hx : ∃ c : ℝ, e x.val = c • v) :
    x = 0 ∨ e x.val ∉ Submodule.span ℝ {restrictedRoot a β} := by
  refine or_iff_not_imp_left.mpr (fun hn hm => ?_)
  obtain ⟨c,hc⟩ := hx
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
  have h0 : e x.val ≠ 0 := fun hz => hn (Subtype.ext (e.map_eq_zero_iff.mp hz))
  have ht0 : t ≠ 0 := fun hz => h0 (by rw [← ht,hz,zero_smul])
  have hc0 : c ≠ 0 := fun hz => h0 (by rw [hc,hz,zero_smul])
  have he : restrictedRoot a β = (t⁻¹ * c) • v := by
    rw [← smul_smul,← hc,← ht,inv_smul_smul₀ ht0]
  have he' : restrictedRoot a β = -(t⁻¹ * c) • -v := by rw [neg_smul,smul_neg,neg_neg,he]
  rw [mem_iff_pos (P := P) hβ he hv.1,mem_iff_pos (P := Q) hβ he' hv.2.1,neg_pos] at hs
  rcases (mul_ne_zero (inv_ne_zero ht0) hc0).lt_or_gt with h|h
  · exact h.not_ge (hs.mpr h).le
  · exact h.not_ge (hs.mp h).le

variable (hR : IsRootSet R) (ha : IsLeviSpace R a) (hl : FullLattice Λ) (ds : Dense S)
  (hb : ∀ P, ∃ (k : ℂ) (C : ℝ), k ≠ 0 ∧ ∀ s ∈ S,
    b P s = k * (‖b P s‖ : ℂ) ∧ 1 ≤ C * ‖b P s‖)
  (hr : ∀ (P Q : ↥(parabolics R a)) (v : a), IsAdjacentAlong R a P.val Q.val v →
    ∀ g : Λ, (∀ x : Λ, (∃ c : ℝ, e x.val = c • v) ↔ ∃ n : ℤ, n • g = x) →
    PhaseQuotient S g (fun s => b Q s / b P s))

include hb in
theorem nonzero (P : ↥(parabolics R a)) (s : RealTorus Λ) (hs : s ∈ S) : b P s ≠ 0 := by
  obtain ⟨_,_,_,h⟩ := hb P
  intro hz
  exact (not_le_of_gt zero_lt_one) (by simpa [hz] using (h s hs).2 : (1 : ℝ) ≤ 0)

include hR ha hl ds hb hr in
private theorem same_side (hβ : β ∈ R) (hs : β ∈ P.val ↔ β ∈ Q.val) :
    Transverse e (restrictedRoot a β) S (fun s => b Q s / b P s) := by
  induction hn : (Q.val \ P.val).card using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases he : P = Q
    · subst Q
      exact .const one_ne_zero (fun s h => div_self (nonzero hb P s h))
    obtain ⟨T,γ,ht,hv,hsub,hγ,hnot⟩ := last_crossing hR ha he
    have hpt := ht β hβ hs
    have hlt : (T.val \ P.val).card < (Q.val \ P.val).card :=
      Finset.card_lt_card ⟨hsub,fun h => hnot (Finset.mem_sdiff.mp (h hγ)).1⟩
    have hT := ih _ (hlt.trans_eq hn) hpt rfl
    obtain ⟨x,hx⟩ := generator e hl (-restrictedRoot a γ)
    have hline := (hx x).mpr ⟨1,one_smul ℤ _⟩
    have hc := transverse_phase ds (off_line (P := T) (Q := Q) hv.symm hβ
      (hpt.symm.trans hs) hline) (hr T Q _ hv.symm x hx)
    exact (hc.mul hT).congr (fun s h => div_mul_div_cancel₀ (nonzero hb T s h))

include hr in
private theorem crossing {g : Λ}
    (hg : ∀ x : Λ, (∃ c : ℝ, e x.val = c • restrictedRoot a β) ↔ ∃ n : ℤ, n • g = x)
    (hv : IsAdjacentAlong R a P.val Q.val v) (h : β ∈ Q.val \ P.val) :
    PhaseQuotient S g (fun s => b Q s / b P s) := by
  obtain ⟨c,hc,he⟩ := changed (P := P) (Q := Q) hv h
  apply hr P Q v hv g
  intro x
  rw [← hg x,he,smul_neg,← neg_smul]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t / -c,by rw [smul_smul,div_mul_cancel₀ _ (neg_ne_zero.mpr hc.ne'),ht]⟩
  · rintro ⟨t,ht⟩
    exact ⟨t * -c,by rw [← smul_smul,ht]⟩

variable {base : ↥(parabolics R a)} (hc : ∃ c : ℂ, c ≠ 0 ∧ ∀ s ∈ S, b base s = c)

include hR ha hl ds hb hr hc in
private theorem first_factor {g : Λ}
    (hg : ∀ x : Λ, (∃ c : ℝ, e x.val = c • restrictedRoot a β) ↔ ∃ n : ℤ, n • g = x)
    (hbase : β ∉ base.val) (hv : IsAdjacentAlong R a P.val Q.val v) (h : β ∈ Q.val \ P.val) :
    ∃ d : ℂ[X], (∀ s ∈ S, d.eval (phase g s) ≠ 0) ∧
      TorusUnit S (fun s => d.eval (phase g s) ^ 2 * (b Q s / b P s)) := by
  obtain ⟨c,hc0,hc'⟩ := hc
  obtain ⟨hq,hp⟩ := Finset.mem_sdiff.mp h
  have ht : Transverse e (restrictedRoot a β) S (b P) := by
    have hu := same_side hR ha hl ds hb hr (P := base) (Q := P) (root_mem Q hq)
      (iff_of_false hbase hp)
    exact (hu.mul (.const hc0 hc')).congr (fun s hs => div_mul_cancel₀ _ (nonzero hb base s hs))
  obtain ⟨u,_,hu,hp'⟩ := hb P
  obtain ⟨w,M,hw,hq'⟩ := hb Q
  refine (crossing hr (P := P) (Q := Q) hg hv h).clear (M := M) ds
    ((hg g).mpr ⟨1,one_smul ℤ _⟩) ht ?_ (div_ne_zero hw hu) ?_
  · intro s hs
    rw [div_mul_cancel₀ _ (nonzero hb P s hs)]
    exact (hq' s hs).2
  · intro s hs
    rw [norm_div, Complex.ofReal_div, ← mul_div_mul_comm, ← (hq' s hs).1, ← (hp' s hs).1]

/- One polynomial works for all crossings gaining a specified root outside the base. -/
include hR ha hl ds hb hr hc in
theorem one_wall (β : B) :
    ∃ (g : Λ) (d : ℂ[X]), (∃ c : ℝ, e g.val = c • restrictedRoot a β) ∧
      (∀ s ∈ S, d.eval (phase g s) ≠ 0) ∧
      ∀ P Q : ↥(parabolics R a), ∀ v, IsAdjacentAlong R a P.val Q.val v →
        β ∈ Q.val \ P.val → β ∉ base.val →
        TorusUnit S (fun s => d.eval (phase g s) ^ 2 * (b Q s / b P s)) := by
  obtain ⟨g,hg⟩ := generator e hl (restrictedRoot a β)
  have hline := (hg g).mpr ⟨1,one_smul ℤ _⟩
  by_cases hx : ∃ P Q : ↥(parabolics R a), ∃ v, IsAdjacentAlong R a P.val Q.val v ∧
      β ∈ Q.val \ P.val ∧ β ∉ base.val
  · obtain ⟨T,U,t,ht,h,hbase⟩ := hx
    obtain ⟨d,hd,hu⟩ := first_factor hR ha hl ds hb hr hc (P := T) (Q := U) hg hbase ht h
    refine ⟨g,d,hline,hd,fun P Q v hv h' _ => ?_⟩
    have hf := crossing hr (P := T) (Q := U) hg ht h
    have hf' := crossing hr (P := P) (Q := Q) hg hv h'
    obtain ⟨huβ,htβ⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hqβ,hpβ⟩ := Finset.mem_sdiff.mp h'
    have hβ := root_mem U huβ
    have ht₁ := same_side hR ha hl ds hb hr (P := U) (Q := Q) hβ (iff_of_true huβ hqβ)
    have ht₂ := same_side hR ha hl ds hb hr (P := P) (Q := T) hβ (iff_of_false hpβ htβ)
    have hz := (hf'.div hf).of_transverse ds hline ((ht₁.mul ht₂).congr (by
      intro s hs
      rw [div_div_div_comm,div_eq_mul_inv (b Q s / b U s),inv_div]))
    refine (hu.mul hz).congr (fun s hs => ?_)
    rw [mul_assoc,mul_div_cancel₀ _ (div_ne_zero (nonzero hb U s hs) (nonzero hb T s hs))]
  · exact ⟨g,1,hline,by simp,fun P Q v hv h hbase => (hx ⟨P,Q,v,hv,h,hbase⟩).elim⟩

end Langlands.Stabilization.Local.WeightedPadic.ChamberScalar
