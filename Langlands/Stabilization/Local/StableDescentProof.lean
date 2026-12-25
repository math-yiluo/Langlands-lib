import Langlands.Stabilization.Local.StableDescent
import Langlands.Stabilization.Local.StableThetaProof

/-! # Stable descent by grouping elliptic parameters -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer CompactSystem

universe u v w r t k z l m n p

variable {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) {U : Type p} [AddCommGroup U] [Module ℂ U]

theorem expand (base : Row A U) (G : ι) (x : (A G).Q) :
    ∑ s : S.Param G, S.indexAt G s • S.subtract base (S.groupAt G s) (S.inputAt G x s) =
      base G x := by
  rw [Fintype.sum_option]
  simp only [indexAt, groupAt, inputAt, one_smul]
  exact eq_sub_iff_add_eq.mp (S.subtract_apply base G x)

namespace Coordinates

private theorem regroup {I : Type*} {J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (π : I → J) (a : I → ℂ) (b w : J → ℂ) (f : I → U) (g : J → U)
    (hc : ∀ j, ((univ.filter fun i => π i = j ∧ a i ≠ 0).card : ℂ) * w j = b j)
    (h : ∀ i, a i ≠ 0 → a i = w (π i) ∧ f i = g (π i)) :
    ∑ i, a i • f i = ∑ j, b j • g j := by
  rw [← sum_fiberwise univ π]
  refine sum_congr rfl fun j _ => ?_
  let t := univ.filter fun i => π i = j ∧ a i ≠ 0
  have e : ∑ i ∈ t, a i • f i = ∑ i ∈ univ.filter (fun i => π i = j), a i • f i := by
    refine sum_subset (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩) ?_
    intro i hi hn
    have ha : a i = 0 := by
      by_contra hne
      exact hn (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2, hne⟩)
    rw [ha, zero_smul]
  rw [← e, ← hc j, mul_smul, Nat.cast_smul_eq_nsmul, ← sum_const]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨he, hn⟩ := (mem_filter.mp hi).2
  rw [(h i hn).1, (h i hn).2, he]

variable {κ : Type l} [Fintype κ] {C D : κ → Tests.{u,v}}
    (T : StableSystem.{u,v,l,m,k} C D W)
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type n} [Group H] (P : Coordinates ι κ E H)
    (base' : Row C U) (c : ∀ G L, (A G).Q →ₗ[ℂ] (C L).Q)

omit [Fintype κ] in
private theorem compare_inputs {K L : κ} (h : K = L) (x : (C K).Q) (y : (C L).Q)
    (same : (h ▸ x : (C L).Q) = y ∨ T.Descends base' K)
    (proj : T.proj L (h ▸ x) = T.proj L y) :
    T.subtract base' K x = T.subtract base' L y := by
  subst L
  rcases same with e | hd
  · exact congrArg _ e
  · rw [← (T.descends_iff base' K).mp hd x, proj, (T.descends_iff base' K).mp hd y]

private theorem double_sum (hr : P.Reindex S T c)
    (hs : ∀ G s L, P.left S G (some s, L) ≠ 0 → T.Descends base' L)
    (G : ι) (x : (A G).Q) :
    (∑ s : S.Param G, S.indexAt G s • ∑ L, P.e (S.groupAt G s) L •
      T.subtract base' L (c (S.groupAt G s) L (S.inputAt G x s))) =
    ∑ L, P.d G L • base' L (c G L x) := by
  obtain ⟨π, w, hc, he⟩ := hr G
  let f := fun a : S.Param G × κ => T.subtract base' a.2
    (c (S.groupAt G a.1) a.2 (S.inputAt G x a.1))
  let g := fun b : Σ L, T.Param L => T.subtract base' (T.groupAt b.1 b.2)
    (T.inputAt b.1 (c G b.1 x) b.2)
  have eq : ∑ a, P.left S G a • f a = ∑ b, P.right T G b • g b := by
    refine regroup π _ _ w _ _ hc ?_
    intro a hn
    obtain ⟨hw, h, hy⟩ := he a hn
    refine ⟨hw, compare_inputs T base' h _ _ ?_ (hy x).2⟩
    cases a with
    | mk s L =>
      cases s with
      | none => exact Or.inl ((hy x).1 rfl)
      | some s => exact Or.inr (hs G s L hn)
  rw [Fintype.sum_prod_type, Fintype.sum_sigma] at eq
  simp only [left, right, f, g, mul_smul, ← Finset.smul_sum] at eq
  refine eq.trans (sum_congr rfl fun L _ => ?_)
  exact congrArg (fun v => P.d G L • v) (T.expand base' L (c G L x))

theorem stableDescent : StableDescentStatement.{u,v,w,r,t,k,z,l,m,n,p} := by
  intro ι A B W _ _ S κ _ C D T E _ _ _ H _ P V _ _ U _ _ base base' p c hr hs hb G
  induction G using (measure S.dim).wf.induction with
  | h G ih =>
    intro x
    have e := P.double_sum S T base' c hr hs G x
    rw [Fintype.sum_option, ← hb] at e
    simp only [indexAt, groupAt, inputAt, one_smul] at e
    rw [S.subtract_apply base G x, map_sub, map_sum, ← e, sub_eq_iff_eq_add]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [map_smul, stable, LinearMap.comp_apply, ih (S.child G s) (S.smaller G s)]
    rfl

end Coordinates
end Langlands.Stabilization.Local.StableSystem
