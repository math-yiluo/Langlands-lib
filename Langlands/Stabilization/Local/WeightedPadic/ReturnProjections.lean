import Langlands.Stabilization.Local.WeightedPadic.ReturnSplitting
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Projections from a separating family of simultaneous eigenfunctionals -/

noncomputable section
open Classical Module Submodule

namespace Langlands.Stabilization.Local.WeightedPadic.ReturnProjections

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {ι : Type*} (A : ι → H →L[ℂ] H)

private theorem interpolate (b : ι → ℂ) (I : Finset (ι → ℂ)) (hn : b ∉ I) :
    ∃ P : H →L[ℂ] H,
      (∀ W, (∀ i, Commute (A i) W) → Commute P W) ∧
      ∀ (l : H →ₗ[ℂ] ℂ) (c : ι → ℂ), (∀ i x, l (A i x) = c i * l x) →
        (c = b → ∀ x, l (P x) = l x) ∧ (c ∈ I → ∀ x, l (P x) = 0) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1,fun W _ => Commute.one_left W,fun _ _ _ => ⟨fun _ _ => rfl,by simp⟩⟩
  | @insert a I _ ih =>
    have hne : b ≠ a := fun h => hn (Finset.mem_insert.mpr (.inl h))
    have hn' : b ∉ I := fun h => hn (Finset.mem_insert_of_mem h)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    obtain ⟨P,hP,hv⟩ := ih hn'
    refine ⟨(b i - a i)⁻¹ • ((A i - a i • 1) * P),fun W hw => ?_,fun l c hc => ?_⟩
    · have h₁ : Commute (a i • (1 : H →L[ℂ] H)) W := by
        unfold Commute SemiconjBy
        rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
      unfold Commute SemiconjBy
      rw [smul_mul_assoc,mul_smul_comm,(((hw i).sub_left h₁).mul_left (hP W hw)).eq]
    · have hcalc (x : H) :
          l (((b i - a i)⁻¹ • ((A i - a i • 1) * P) : H →L[ℂ] H) x) =
            (b i - a i)⁻¹ * ((c i - a i) * l (P x)) := by
        simp only [smul_apply,mul_apply_eq_comp,
          sub_apply,one_apply_eq_self,map_smul,map_sub,
          hc,smul_eq_mul,sub_mul]
      constructor
      · rintro rfl x
        rw [hcalc,(hv l c hc).1 rfl x,inv_mul_cancel_left₀ (sub_ne_zero.mpr hi)]
      intro h x
      rw [hcalc]
      rcases Finset.mem_insert.mp h with rfl | h
      · simp
      · rw [(hv l c hc).2 h, mul_zero,mul_zero]

variable [FiniteDimensional ℂ H]

private theorem separate (L : Finset (H →ₗ[ℂ] ℂ)) (hL : span ℂ (L : Set (H →ₗ[ℂ] ℂ)) = ⊤)
    {x y : H} (h : ∀ l ∈ L, l x = l y) : x = y := by
  have hle : span ℂ (L : Set (H →ₗ[ℂ] ℂ)) ≤ LinearMap.ker (Dual.eval ℂ H (x - y)) := by
    apply span_le.mpr
    intro l hl
    rw [SetLike.mem_coe,LinearMap.mem_ker,Dual.eval_apply,map_sub,h l hl,sub_self]
  rw [hL,top_le_iff,LinearMap.ker_eq_top] at hle
  exact sub_eq_zero.mp ((Module.evalEquiv ℂ H).map_eq_zero_iff.mp hle)

/-- A finite resolution of the identity commuting with the common commutant. -/
theorem resolve (h : ∀ x : H, x ≠ 0 → ∃ l : H →ₗ[ℂ] ℂ, l x ≠ 0 ∧
    ∀ i, ∃ c : ℂ, ∀ y, l (A i y) = c * l y) :
    ∃ (n : ℕ) (T : Fin n → H →L[ℂ] H), ∑ i, T i = 1 ∧ ∀ i,
      T i ≠ 0 ∧ T i * T i = T i ∧ (∀ j, i ≠ j → T i * T j = 0) ∧
      (∀ W, (∀ k, Commute (A k) W) → Commute (T i) W) ∧
      ∀ k, ∃ c : ℂ, A k * T i = c • T i := by
  let U : Set (H →ₗ[ℂ] ℂ) := {l | l ≠ 0 ∧ ∃ b : ι → ℂ, ∀ k x, l (A k x) = b k * l x}
  have hU : span ℂ U = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    obtain ⟨l,hl,hc⟩ := h x hx
    choose c hc using hc
    exact ⟨l,⟨fun h => hl (by rw [h]; rfl),c,hc⟩,hl⟩
  obtain ⟨L,hL,_,hspan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ U
  have ext := @separate H _ _ _ L (hspan.trans hU)
  have he (l) (hl : l ∈ L) : ∃ b : ι → ℂ, ∀ k x, l (A k x) = b k * l x := (hL hl).2
  choose! b hb using he
  let I := L.image b
  have hmem (l) (hl : l ∈ L) : b l ∈ I := Finset.mem_image_of_mem _ hl
  choose T hT hv using fun c => interpolate A c (I.erase c) (Finset.notMem_erase _ _)
  have ht (c) (l) (hl : l ∈ L) (x) : l (T c x) = if b l = c then l x else 0 := by
    have h' := hv c l (b l) (hb l hl)
    split
    · exact h'.1 ‹_› x
    · exact h'.2 (Finset.mem_erase.mpr ⟨‹_›,hmem l hl⟩) x
  have hsum : ∑ c ∈ I, T c = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext
    intro l hl
    rw [sum_apply,map_sum,one_apply_eq_self]
    simp only [ht _ l hl,Finset.sum_ite_eq,ite_eq_left (hmem l hl)]
  let e := (Fintype.equivFin ↥I).symm
  refine ⟨_,fun i => T (e i).val,?_,fun i => ⟨?_,?_,?_,hT _,?_⟩⟩
  · rw [e.sum_comp (fun c => T c.val)]
    simpa only [Finset.univ_eq_attach,Finset.sum_attach] using hsum
  · obtain ⟨l,hl,hl'⟩ := Finset.mem_image.mp (e i).prop
    intro hz
    dsimp only at hz
    apply (hL hl).1
    ext x
    rw [← hl'] at hz
    simpa [hz] using (ht (b l) l hl x).symm
  · apply ContinuousLinearMap.ext
    intro x
    apply ext
    intro l hl
    rw [mul_apply_eq_comp,ht _ l hl,ht _ l hl]
    split <;> rfl
  · intro j hij
    have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    apply ContinuousLinearMap.ext
    intro x
    apply ext
    intro l hl
    rw [mul_apply_eq_comp,ht _ l hl,ht _ l hl,zero_apply,map_zero]
    split
    · rename_i heq
      rw [heq,ite_eq_right hne]
    · rfl
  · intro k
    refine ⟨(e i).val k,?_⟩
    apply ContinuousLinearMap.ext
    intro x
    apply ext
    intro l hl
    rw [mul_apply_eq_comp,hb l hl,smul_apply,map_smul,
      smul_eq_mul,ht _ l hl]
    split
    · rename_i heq
      rw [heq]
    · simp

end Langlands.Stabilization.Local.WeightedPadic.ReturnProjections
