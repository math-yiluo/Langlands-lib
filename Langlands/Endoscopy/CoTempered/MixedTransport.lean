import Langlands.Endoscopy.CoTempered.MixedSigned

/-! # Independence of the two maps of a nonsplit mixed extension -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedTransition.Extension
universe g u v w

variable {G : Type g} [Group G] {U : Type u} [AddCommGroup U] [Module ℂ U]
  {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
  {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}
  (e : Extension δ I π)

/-- An irreducible quotient map to the specified target is proportional to
`e.q`. Its restriction to the submodule must vanish by nonsplitting. -/
theorem quotient_scalar (hδ : δ.IsIrreducible) (hπ : π.IsIrreducible) (hW : ScalarEnd π)
    (p : I.IntertwiningMap π) (hp : Function.Surjective p) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ y, p y = b • e.q y := by
  let := hδ
  let := hπ
  have h0 : p.comp e.j = 0 := by
    rcases Representation.IsIrreducible.bijective_or_eq_zero (p.comp e.j) with h | h
    · let f := (p.comp e.j).ofBijective h
      exact (e.nonsplit ⟨f.symm.toIntertwiningMap.comp p, fun x => f.symm_apply_apply x⟩).elim
    · exact h
  have factor (x y : V) (h : e.q x = e.q y) : p x = p y := by
    have hx : x - y ∈ e.j.toLinearMap.range := by
      rw [e.exactness]
      change e.q (x-y) = 0
      rwa [map_sub,sub_eq_zero]
    obtain ⟨u,hu⟩ := hx
    rw [← sub_eq_zero, ← map_sub, ← hu]
    exact congrArg (fun f : δ.IntertwiningMap π => f u) h0
  obtain ⟨s,hs⟩ := e.q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr e.surj)
  have hs' (w : W) : e.q (s w) = w := LinearMap.congr_fun hs w
  let a : π.IntertwiningMap π :=
    ⟨p.toLinearMap.comp s, fun g => LinearMap.ext fun x => by
      change p (s (π g x)) = π g (p (s x))
      rw [← p.isIntertwining _ _]
      apply factor
      rw [e.q.isIntertwining _ _,hs',hs']⟩
  obtain ⟨b,hb⟩ := hW a
  have eq (x) : p x = b • e.q x := (factor x (s (e.q x)) (hs' _).symm).trans
    (congrArg (fun f : π.IntertwiningMap π => f (e.q x)) hb)
  refine ⟨b, ?_, eq⟩
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨x,rfl⟩ := hp w
  intro h
  exact hw ((eq x).trans (by rw [h, zero_smul]))

/-- The inclusion in `e` factors through the other inclusion by a scalar. -/
theorem inclusion_scalar (hU : ScalarEnd δ)
    (i : δ.IntertwiningMap I) (hi : Function.Injective i)
    (hr : ∀ x, e.j x ∈ i.toLinearMap.range) :
    ∃ c : ℂ, ∀ x, e.j x = c • i x := by
  let f := LinearEquiv.ofInjective i.toLinearMap hi
  let a := f.symm.toLinearMap ∘ₗ e.j.toLinearMap.codRestrict _ hr
  have ha (x : U) : i (a x) = e.j x :=
    LinearEquiv.ofInjective_symm_apply i.toLinearMap (h := hi) ⟨e.j x, hr x⟩
  have he (g : G) (x : U) : a (δ g x) = δ g (a x) := by
    apply hi
    rw [ha, i.isIntertwining, ha, e.j.isIntertwining]
  obtain ⟨c,hc⟩ := hU (a.intertwiningMap_of_isIntertwiningMap δ δ he)
  have h (x : U) : a x = c • x := congrArg (fun t : δ.IntertwiningMap δ => t x) hc
  exact ⟨c, fun x => by rw [← ha, h, map_smul]⟩

/-- An action with prescribed restrictions for one short exact sequence
also has those restrictions for any specified nonsplit sequence with the
same three representations and irreducible Schur ends. -/
def signedOfMaps (hδ : δ.IsIrreducible) (hπ : π.IsIrreducible) (hU : ScalarEnd δ) (hW : ScalarEnd π)
    (i : δ.IntertwiningMap I) (p : I.IntertwiningMap π)
    (h : Function.Injective i ∧ i.toLinearMap.range = p.toLinearMap.ker ∧ Function.Surjective p)
    (θ : G ≃* G) (r β : ℂ) (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W) (T : Module.End ℂ V)
    (hT : ∀ g y, T (I g y) = I (θ g) (T y)) (hS : ∀ g u, S (δ g u) = δ (θ g) (S u))
    (sub : ∀ x, T (i x) = r • i (S x)) (quot : ∀ y, p (T y) = β • A (p y)) :
    MixedOperators.Signed e θ r β S A where
  signed := T
  twists := hT
  twistsSub := hS
  sub := by
    obtain ⟨b,_,hb⟩ := e.quotient_scalar hδ hπ hW p h.2.2
    have hr (x) : e.j x ∈ i.toLinearMap.range := by
      rw [h.2.1]
      change p (e.j x) = 0
      have hx : e.q (e.j x) = 0 := by
        change e.j x ∈ e.q.toLinearMap.ker
        rw [← e.exactness]
        exact ⟨x,rfl⟩
      rw [hb,hx,smul_zero]
    obtain ⟨c,hc⟩ := e.inclusion_scalar hU i h.1 hr
    intro x
    rw [hc, map_smul, sub, hc, smul_comm]
  quot := by
    obtain ⟨b,hb0,hb⟩ := e.quotient_scalar hδ hπ hW p h.2.2
    intro y
    apply smul_right_injective W hb0
    dsimp only
    rw [← hb, quot, hb, map_smul, smul_comm]

end Langlands.Endoscopy.CoTempered.MixedTransition.Extension
