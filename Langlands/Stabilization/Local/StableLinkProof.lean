import Langlands.Stabilization.Local.StableLink
import Langlands.Stabilization.Local.EndoscopicLinkProof

/-! # Proof of the stable link by cancellation of the proper parameters -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm CompactSystem
  EndoscopicFamily LinkExpansion

universe u v w r k x z p q t

private theorem changeLevis {L K T : Type*} [Fintype L] [Fintype K] {a : T → ℂ}
    {V : L → Type*} [∀ l, AddCommGroup (V l)] [∀ l, Module ℂ (V l)]
    (R : LinkExpansion a V) (s : T) (g : K → ℂ)
    (e : K ≃ {l // R.D.leviElliptic l (R.D.project l s)})
    (h : ∀ i, g i = R.term s (e i).val) : ∑ i, g i = ∑ l, R.term s l := by
  let p := fun l => R.D.leviElliptic l (R.D.project l s)
  calc
    ∑ i, g i = ∑ l : Subtype p, R.term s l.val := Fintype.sum_equiv e _ _ h
    _ = ∑ l ∈ univ.filter p, R.term s l :=
      (sum_subtype _ (fun l => by simp [p]) (R.term s)).symm
    _ = _ := by
      refine sum_subset (filter_subset _ _) fun l hl hn => ?_
      have hp : ¬p l := fun h' => hn (mem_filter.mpr ⟨hl,h'⟩)
      exact ite_eq_right hp

theorem stableLink : StableLinkStatement.{u,v,w,r,k,x,z,p,q,t} := by
  intro ordinary ι A B W _ _ S D cI δ L _ _ _ _ Y _ _ P θ data
  let base : Row A ℂ := fun H => cI H δ
  have link : S.LinkFormula base P θ := by
    intro G
    induction G using (measure S.dim).wf.induction with
    | h G ih =>
      intro f
      obtain ⟨V, _, _, Q, θE, R, ⟨d⟩, hθ, hQ, h0, he⟩ := data G f
      have hchild (s : S.Proper G) :
          S.stable base (S.child G s) (S.transfer G s f) = ∑ l, R.term (some s) l := by
        obtain ⟨e, h⟩ := he s
        change S.stableIntegral base (S.child G s) (S.lift (S.child G s) (S.transfer G s f)) = _
        rw [ih _ (S.smaller G s)]
        exact changeLevis R (some s) _ e h
      have hc := d.link ordinary
      rw [principalIntegral_eq] at hc
      simp_rw [hQ] at hc
      rw [← regroup R θE hθ, Fintype.sum_option] at hc
      simp only [fullWeight, one_mul, h0] at hc
      rw [stableIntegral, S.subtract_apply]
      simp only [hchild, smul_eq_mul]
      exact sub_eq_iff_eq_add.mpr hc
  refine ⟨link, ?_⟩
  intro G f h
  rw [link G f, sum_eq_single_of_mem ⊥ (mem_univ _)]
  intro l _ hl
  rw [h l hl, map_zero]

end Langlands.Stabilization.Local.StableSystem
