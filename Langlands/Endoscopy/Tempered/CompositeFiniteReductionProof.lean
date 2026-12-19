import Langlands.Endoscopy.Tempered.CompositeFiniteReductionStatement
import Langlands.Endoscopy.Real.RestrictedComparisonProof
import Langlands.Endoscopy.Real.ProductExtractionProof

/-! # The nonarchimedean composite identity from the global inputs -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Tempered.CompositeFinite

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Real
open Langlands.Endoscopy.Real.RestrictedTrace

universe u v w i g r o a s p q t k c ia js rr

/-- Each retained finite input gives the local identity. -/
theorem RetainedInput.identity {N : ℕ} {P : LocalFormPair.{p}} (h : RetainedInput N P) :
    P.twisted = P.stable := by
  cases h with
  | descent Q m _ T ht hs hl => rw [ht, hs, hl]
  | small _ hi => exact hi

/-- Equal forms satisfy the cross relation used by the Library's extraction. -/
theorem crossRelation_of_eq {P : LocalFormPair.{rr}} (h : P.twisted = P.stable) :
    CrossRelation P := by
  intro x y
  rw [h, mul_comm]

/-- The composite identity at `u` with no further local factor: the global product
identity at all places is cancelled at the places other than `u`. -/
theorem compositeFiniteReduction :
    CompositeFiniteReductionStatement.{u,v,w,i,g,r,o,a,s,p,q,t,k,c,ia,js,rr} := by
  intro W _ _ K B Dt yp ym L P D A S _ _ d aux fin T _ hm hv hs he hi hn hf ht hr hfin hz
  have hc := restrictedComparison P D hm hv hs he hi
  have hF := productExtraction D (family L d aux fin) T hc hn hf ht
    (crossRelation_of_eq hr.1) (fun a => crossRelation_of_eq (hr.2 a))
  have hd : d.twisted = d.stable := hr.1
  have ha : ∀ a, (aux a).twisted = (aux a).stable := hr.2
  have hs' : ∀ s, (fin s).twisted = (fin s).stable := fun s => (hfin s).identity
  obtain ⟨xd, hxd⟩ := hz.distinguished
  choose ya hya using hz.auxiliary
  choose zs hzs using hz.finite
  refine ⟨0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
  intro f k hp hm' hmatch x
  obtain ⟨x0, htw, hst⟩ := L.exists_forms_of_matches f hp hm' hmatch
  have h : d.twisted xd * (∏ a, (aux a).twisted (ya a)) *
      (L.forms.twisted x0 * ∏ s, (fin s).twisted (zs s)) =
      d.stable xd * (∏ a, (aux a).stable (ya a)) *
      (L.forms.stable x0 * ∏ s, (fin s).stable (zs s)) := by
    have h0 := hF xd ya
      (fun o => Option.rec (motive := fun o => ((family L d aux fin).finite o).Test) x0 zs o)
    rw [Fintype.prod_option, Fintype.prod_option] at h0
    exact h0
  rw [hd, htw, hst] at h
  simp only [ha, hs'] at h
  have hne : d.stable xd * (∏ a, (aux a).stable (ya a)) * (∏ s, (fin s).stable (zs s)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hxd ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun a _ => hya a
    · exact Finset.prod_ne_zero_iff.mpr fun s _ => hzs s
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  apply mul_left_cancel₀ hne
  linear_combination h

end Langlands.Endoscopy.Tempered.CompositeFinite
