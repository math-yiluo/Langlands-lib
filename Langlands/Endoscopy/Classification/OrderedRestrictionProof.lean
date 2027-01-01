import Langlands.Endoscopy.Classification.OrderedRestriction

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis MeasureTheory SimultaneousTransfer PrincipalCuts
universe u v w i g r o a b

namespace LocalGroup

theorem SameOrbit.eval_eq {G : LocalGroup.{g}} {A B : Orbit G 1}
    (h : SameOrbit A B) {v : Orbit G 1 → ℂ} (hv : CompatibleValues v) : v A = v B := by
  obtain ⟨hd,e,he,hc⟩ := h
  have eq := hv A B e he hc
  rw [← hd] at eq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr A.positive.ne') eq

theorem RestrictionFactors.coeff_eq {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I J : Type} {l : I → ℂ} {g : J → ℂ}
    {e : I ≃ J} {c : ℂˣ} (h : RestrictionFactors F l g e c)
    (hb : Bifactor.LeviBifactorStatement.{b,0,0}) (i : I) : l i = (c : ℂ) * g (e i) := by
  obtain ⟨b,B,δ,Δ,hl,hg,hδ,hΔ,hr,hp,h0⟩ := h
  obtain ⟨i₀,hi₀⟩ := h0 ⟨i⟩
  have cmp := hb b B (fun x y => e x = y) (by rintro x _ rfl; exact hr x)
    (by rintro x _ rfl y _ rfl; exact hp x y)
  rw [hl,hg,cmp.2 δ Δ c hδ hΔ ⟨i₀,e i₀,rfl,hi₀⟩ i (e i) rfl]
  rfl

private theorem joint_sum {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (e : I × J ≃ K × L) (c : ℂ) (x : I → ℂ) (y : J → ℂ) (z : K → ℂ) (w : L → ℂ)
    (h : ∀ a, x a.1 * y a.2 = c * (z (e a).1 * w (e a).2)) :
    (∑ i, x i) * (∑ j, y j) = c * ((∑ k, z k) * (∑ l, w l)) := by
  rw [Fintype.sum_mul_sum, Fintype.sum_mul_sum,
    ← Fintype.sum_prod_type (fun a : I × J => x a.1 * y a.2),
    ← Fintype.sum_prod_type (fun a : K × L => z a.1 * w a.2), Finset.mul_sum]
  exact Fintype.sum_equiv e (fun a => x a.1 * y a.2) (fun a => c * (z a.1 * w a.2)) h

end LocalGroup

namespace PacketTable.Transfers
open LocalGroup

theorem orderedRestriction : OrderedRestrictionStatement.{u,v,w,i,g,r,o,a,b} := by
  intro hb W _ _ K B D x s Y F _ _ _ _ h
  obtain ⟨S,P,N,hh⟩ := h
  refine ⟨S,P,N,?_⟩
  intro p z γ
  obtain ⟨A,U,V,E,H,J,δ,c,e,t,hs,hf,ht⟩ := hh p z γ
  refine ⟨A,U,V,E,H,J,Finsupp.single δ (c : ℂ),?_,?_⟩
  · intro v hv
    rw [Finsupp.sum_single_index (by simp)]
    change (∑ j, A.coeff j * v (E.lift j)) =
      (c : ℂ) * ∑ j, (S δ).coeff j * v ((S δ).orbit j)
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ fun j => ?_
    rw [hf.coeff_eq hb j, (hs j).eval_eq hv, mul_assoc]
  · intro v w hv hw
    rw [Finsupp.sum_single_index (by simp)]
    refine joint_sum t (c : ℂ) (fun j => U.coeff j * v (H.lift j))
      (fun j => V.coeff j * w (J.lift j)) (fun j => (P δ).coeff j * v ((P δ).orbit j))
      (fun j => (N δ).coeff j * w ((N δ).orbit j)) ?_
    intro j
    obtain ⟨hp,hn,hc⟩ := ht j
    rw [hp.eval_eq hv, hn.eval_eq hw, mul_mul_mul_comm (U.coeff j.1), hc]
    ring

end PacketTable.Transfers
end Langlands.Endoscopy.Classification
