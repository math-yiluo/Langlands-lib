import Langlands.Algebra.HarishChandra.HighestWeightParameterCharacter

/-! # The finite Weyl sum for translation off and onto a wall -/

noncomputable section

open scoped Classical

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (W : Subgroup (E ≃ₗ[ℂ] E))
  {K : Type*} (Λ₀ Λ₁ : E) (μ : K → E)

/-- At each translate of the starting parameter `Λ₁`, precisely one weight
index reaches the orbit of `Λ₀`, and it reaches the corresponding translate. -/
def IsUniqueWallShift : Prop :=
  ∀ w : W, ∃ i : K, w.val Λ₁ + μ i = w.val Λ₀ ∧
    ∀ j, (∃ s : W, s.val (w.val Λ₁ + μ j) = Λ₀) → j = i

/-- For a Weyl-stable weight family it suffices to check the shift at the
original parameter. -/
theorem isUniqueWallShift_of_perm
    (hμ : ∀ w : W, ∃ σ : Equiv.Perm K, ∀ i, μ (σ i) = w.val (μ i))
    (i : K) (hi : Λ₁ + μ i = Λ₀)
    (h : ∀ j, (∃ s : W, s.val (Λ₁ + μ j) = Λ₀) → j = i) :
    IsUniqueWallShift W Λ₀ Λ₁ μ := by
  intro w
  obtain ⟨σ, hσ⟩ := hμ w
  refine ⟨σ i, by rw [hσ, ← map_add, hi], ?_⟩
  rintro j ⟨s, hs⟩
  obtain ⟨k, rfl⟩ := σ.surjective j
  rw [hσ, ← map_add] at hs
  exact congrArg σ (h k ⟨s * w, hs⟩)

theorem IsUniqueWallShift.eq_of_weight_eq (h : IsUniqueWallShift W Λ₀ Λ₁ μ)
    {w : W} {i j : K} (hi : w.val Λ₁ + μ i = w.val Λ₀) (hj : μ j = μ i) : j = i := by
  obtain ⟨k, _, hu⟩ := h w
  have he : ∃ t : W, t.val (w.val Λ₁ + μ i) = Λ₀ :=
    ⟨w⁻¹, by rw [hi]; exact w.val.symm_apply_apply _⟩
  exact (hu j (by rw [hj]; exact he)).trans (hu i he).symm

variable [Fintype W] [Fintype K]

/-- In a round trip starting at `α`, the surviving dual weights are in
bijection with the Weyl elements sending `Λ₀` to `α`. -/
theorem card_offWallWeights (hreg : Function.Injective fun w : W => w.val Λ₁)
    (h : IsUniqueWallShift W Λ₀ Λ₁ μ) (α : E) (horb : ∃ t : W, t.val α = Λ₀) :
    (Finset.univ.filter fun i => ∃ s : W, s.val (α - μ i) = Λ₁).card =
      (Finset.univ.filter fun w : W => w.val Λ₀ = α).card := by
  choose k hk hu using h
  have hα (w : W) (hw : w.val Λ₀ = α) : α - μ (k w) = w.val Λ₁ := by
    rw [← hw, ← hk, add_sub_cancel_right]
  symm
  refine Finset.card_bij (fun w _ => k w) ?_ ?_ ?_
  · intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w⁻¹, ?_⟩
    rw [hα w (Finset.mem_filter.mp hw).2]
    exact w.val.symm_apply_apply _
  · intro w hw v hv he
    apply hreg
    change w.val Λ₁ = v.val Λ₁
    rw [← hα w (Finset.mem_filter.mp hw).2, ← hα v (Finset.mem_filter.mp hv).2, he]
  · intro i hi
    obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hi).2
    have he : (s⁻¹ : W).val Λ₁ + μ i = α := by
      rw [← hs]
      change s.val.symm (s.val (α - μ i)) + μ i = α
      rw [s.val.symm_apply_apply, sub_add_cancel]
    obtain ⟨t, ht⟩ := horb
    have hi' := hu s⁻¹ i ⟨t, by rw [he, ht]⟩
    rw [hi', hk] at he
    exact ⟨s⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, hi'.symm⟩

omit [Fintype K] in
theorem card_weylFiber_eq_stabilizer (α : E) (horb : ∃ t : W, t.val α = Λ₀) :
    (Finset.univ.filter fun w : W => w.val Λ₀ = α).card =
      (Finset.univ.filter fun w : W => w.val Λ₀ = Λ₀).card := by
  obtain ⟨t, ht⟩ := horb
  refine Finset.card_bij (fun w _ => t * w) ?_ ?_ ?_
  · intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change t.val (w.val Λ₀) = Λ₀
    rw [(Finset.mem_filter.mp hw).2, ht]
  · exact fun _ _ _ _ h => mul_left_cancel h
  · intro w hw
    refine ⟨t⁻¹ * w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left _ _⟩
    change t.val.symm (w.val Λ₀) = α
    rw [(Finset.mem_filter.mp hw).2]
    exact t.val.symm_apply_eq.mpr ht.symm

/-- A projected round trip multiplies each term by the stabilizer order.
The dual coefficients need only cancel on the weights reaching the wall. -/
theorem sum_wallRoundTrip (hreg : Function.Injective fun w : W => w.val Λ₁)
    (h : IsUniqueWallShift W Λ₀ Λ₁ μ) (α : E) (horb : ∃ t : W, t.val α = Λ₀)
    (a b : K → ℂ) (hab : ∀ (w : W) i, w.val Λ₁ + μ i = w.val Λ₀ → a i * b i = 1)
    (f : E → ℂ) :
    (∑ i, if ∃ s : W, s.val (α - μ i) = Λ₁ then
      ∑ j, if ∃ t : W, t.val (α - μ i + μ j) = Λ₀ then
        a i * b j * f (α - μ i + μ j) else 0 else 0) =
      ((Finset.univ.filter fun w : W => w.val Λ₀ = Λ₀).card : ℂ) * f α := by
  rw [← card_weylFiber_eq_stabilizer W Λ₀ α horb,
    ← card_offWallWeights W Λ₀ Λ₁ μ hreg h α horb, ← Finset.sum_filter,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hi).2
  have he : α - μ i = (s⁻¹ : W).val Λ₁ := (s.val.eq_symm_apply.mpr hs)
  obtain ⟨k, hk, hu⟩ := h s⁻¹
  have hi' : i = k := hu i (by rw [← he, sub_add_cancel]; exact horb)
  subst k
  rw [Finset.sum_eq_single i]
  · rw [sub_add_cancel, ite_eq_left horb, hab s⁻¹ i hk, one_mul]
  · intro j _ hj
    exact ite_eq_right fun ht => hj (hu j (by rw [← he]; exact ht))
  · exact fun h => (h (Finset.mem_univ _)).elim

end Langlands.Algebra.HarishChandra
