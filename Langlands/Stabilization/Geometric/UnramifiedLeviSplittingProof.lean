import Langlands.Stabilization.Geometric.UnramifiedLeviSplitting

/-!
# Proof of the reduction of (8.2) to one place
-/

noncomputable section

universe u v w

namespace Langlands.Stabilization.Geometric

namespace UnramifiedLeviSplitting

variable (X : UnramifiedLeviSplitting.{u,v,w})

/-- The function (8.1) as a finite sum over any finite set containing the support of the
transfer factor. -/
theorem transferred_eq_sum (L : X.Levi) (F : Finset X.Place) (l : X.endoClasses F)
    (s : Finset (X.classes F)) (hs : Function.support (X.transferFactor F l) ⊆ s) :
    X.transferred L F l = ∑ k ∈ s, X.transferFactor F l k * X.weighted L F k :=
  finsum_eq_sum_of_support_subset _ fun _ hk => hs (left_ne_zero_of_mul hk)

/-- The splitting formula for the functions (8.1). -/
theorem transferred_mul (hW : X.WeightedSplits) (L : X.Levi) {F₁ F₂ F : Finset X.Place}
    (hd : Disjoint F₁ F₂) (hu : F₁ ∪ F₂ = F)
    (l₁ : X.endoClasses F₁) (l₂ : X.endoClasses F₂) :
    X.transferred L F (X.endoMul hd hu l₁ l₂) =
      ∑ L₁, ∑ L₂, X.splitting L L₁ L₂ * X.transferred L₁ F₁ l₁ *
        X.transferred L₂ F₂ l₂ := by
  classical
  set s₁ := (X.transferFactor_finite F₁ l₁).toFinset with hs₁
  set s₂ := (X.transferFactor_finite F₂ l₂).toFinset with hs₂
  have h₁ : Function.support (X.transferFactor F₁ l₁) ⊆ s₁ := by
    intro k hk; simpa [s₁] using hk
  have h₂ : Function.support (X.transferFactor F₂ l₂) ⊆ s₂ := by
    intro k hk; simpa [s₂] using hk
  set m := fun x : X.classes F₁ × X.classes F₂ => X.mul hd hu x.1 x.2 with hm
  have hL : X.transferred L F (X.endoMul hd hu l₁ l₂) =
      ∑ x ∈ s₁ ×ˢ s₂, X.transferFactor F (X.endoMul hd hu l₁ l₂) (m x) *
        X.weighted L F (m x) := by
    unfold transferred
    rw [← finsum_comp m (X.mul_bijective hd hu)]
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    have hx' := left_ne_zero_of_mul hx
    simp only [m, X.transferFactor_mul] at hx'
    simp only [Finset.coe_product, Set.mem_prod]
    exact ⟨h₁ (left_ne_zero_of_mul hx'), h₂ (right_ne_zero_of_mul hx')⟩
  rw [hL]
  simp only [m, X.transferFactor_mul, hW L hd hu]
  simp only [X.transferred_eq_sum _ F₁ l₁ s₁ h₁, X.transferred_eq_sum _ F₂ l₂ s₂ h₂]
  rw [← Fintype.sum_prod_type' (fun L₁ L₂ => X.splitting L L₁ L₂ *
    (∑ k ∈ s₁, X.transferFactor F₁ l₁ k * X.weighted L₁ F₁ k) *
    ∑ k ∈ s₂, X.transferFactor F₂ l₂ k * X.weighted L₂ F₂ k)]
  have hR : ∀ q : X.Levi × X.Levi, X.splitting L q.1 q.2 *
      (∑ k ∈ s₁, X.transferFactor F₁ l₁ k * X.weighted q.1 F₁ k) *
      (∑ k ∈ s₂, X.transferFactor F₂ l₂ k * X.weighted q.2 F₂ k) =
      ∑ x ∈ s₁ ×ˢ s₂, X.splitting L q.1 q.2 *
        (X.transferFactor F₁ l₁ x.1 * X.weighted q.1 F₁ x.1) *
        (X.transferFactor F₂ l₂ x.2 * X.weighted q.2 F₂ x.2) := by
    intro q
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  rw [Finset.sum_congr rfl fun q _ => hR q, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Fintype.sum_prod_type' (fun L₁ L₂ => X.splitting L L₁ L₂ * X.weighted L₁ F₁ x.1 *
    X.weighted L₂ F₂ x.2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- The identity (8.2) on every set of `n + 1` places, by induction on `n`. -/
theorem identity_of_card (hW : X.WeightedSplits) (hE : X.EndoscopicSplits)
    (h₁ : ∀ (L : X.Levi) (p : X.Place), X.Identity L {p}) :
    ∀ (n : ℕ) (L : X.Levi) (F : Finset X.Place), F.card = n + 1 → X.Identity L F := by
  intro n
  induction n with
  | zero =>
    intro L F hF
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hF
    exact h₁ L p
  | succ n ih =>
    intro L F hF l
    obtain ⟨p, hp⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
    have hd : Disjoint ({p} : Finset X.Place) (F.erase p) :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase p F)
    have hu : {p} ∪ F.erase p = F := by
      rw [← Finset.insert_eq, Finset.insert_erase hp]
    have hc : (F.erase p).card = n + 1 := by
      rw [Finset.card_erase_of_mem hp, hF]; rfl
    obtain ⟨⟨l₁, l₂⟩, rfl⟩ := X.endoMul_surjective hd hu l
    show X.transferred L F (X.endoMul hd hu l₁ l₂) = X.endoscopic L F (X.endoMul hd hu l₁ l₂)
    rw [X.transferred_mul hW L hd hu, hE L hd hu]
    refine Finset.sum_congr rfl fun L₁ _ => Finset.sum_congr rfl fun L₂ _ => ?_
    rw [h₁ L₁ p l₁, ih L₂ (F.erase p) hc l₂]

/-- Kottwitz's vanishing argument: if a bijection `θ` of the classes preserves `r^L_M` and
multiplies the transfer factor at `ℓ'` by `c ≠ 1`, then `r^L_M(ℓ) = 0`. -/
theorem transferred_eq_zero_of_twist (L : X.Levi) (F : Finset X.Place) (l : X.endoClasses F)
    (θ : X.classes F ≃ X.classes F) (hr : ∀ k, X.weighted L F (θ k) = X.weighted L F k)
    (c : ℂ) (hc : c ≠ 1) (hΔ : ∀ k, X.transferFactor F l (θ k) = c * X.transferFactor F l k) :
    X.transferred L F l = 0 := by
  have hfin : (Function.support fun k => X.transferFactor F l k * X.weighted L F k).Finite :=
    (X.transferFactor_finite F l).subset fun k hk => left_ne_zero_of_mul hk
  have h : X.transferred L F l = c * X.transferred L F l := by
    unfold transferred
    rw [mul_finsum' _ _ hfin, ← finsum_comp_equiv θ]
    refine finsum_congr fun k => ?_
    rw [hΔ, hr, mul_assoc]
  have h' : (1 - c) * X.transferred L F l = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (Ne.symm hc))

/-- The identity (8.2) at one place from the local inputs. -/
theorem identity_single (L : X.Levi) (p : X.Place) (H : X.SingleInputs L p) :
    X.Identity L {p} := by
  apply H.germ
  intro l hl
  by_cases h : H.ramified
  · rw [H.endoscopic_eq_zero h l]
    obtain ⟨c, hc, hΔ⟩ := H.factor_twist h l hl
    exact X.transferred_eq_zero_of_twist L {p} l (H.twist h) (H.weighted_twist h) c hc hΔ
  · exact H.fundamental h l hl

end UnramifiedLeviSplitting

/-- STF I, §8, p. 107: the identity (8.2) at one place. -/
theorem unramifiedLeviSingle : UnramifiedLeviSingleStatement.{u,v,w} :=
  fun X L p H => X.identity_single L p H

/-- STF I, §8, pp. 106–107: the reduction of (8.2) to one place. -/
theorem unramifiedLeviSplitting : UnramifiedLeviSplittingStatement.{u,v,w} := by
  intro X hW
  refine ⟨X.transferred_mul hW, fun hE h₁ L F hF => ?_⟩
  exact X.identity_of_card hW hE h₁ (F.card - 1) L F (by have := hF.card_pos; omega)

/-- STF I, §8, pp. 106–107: (8.2) on every nonempty finite set of places. -/
theorem unramifiedLeviReduction : UnramifiedLeviReductionStatement.{u,v,w} :=
  ⟨unramifiedLeviSingle, unramifiedLeviSplitting⟩

end Langlands.Stabilization.Geometric
