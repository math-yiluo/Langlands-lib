import Langlands.Endoscopy.Weighted.RootRefinement
import Langlands.Endoscopy.Weighted.RootOrdersProof

/-! # Refinement and restriction of Arthur's vectors

Strict multiples have higher degree, so the subgroup vectors determine the
split coefficients recursively. The comparison of orders on indivisible
roots then gives the sum of the restricted coefficients in each direction.
-/

noncomputable section
open Classical

namespace Langlands.Endoscopy.Weighted.Unramified

universe t e f g

/-- Solve the recursion by decreasing degree, with the same induction for uniqueness. -/
private theorem expansion_unique {B K : Type} [Fintype B] (D : RootMultiples B K)
    {W : Type f} [AddCommGroup W] (Y : B → W) : ∃! ρ, D.Expansion Y ρ := by
  let S := fun b => (D.above b).erase b
  let r := fun c b => c ∈ S b
  have hw : WellFounded r := by
    let N := Finset.univ.sup D.degree
    refine Subrelation.wf ?_ (measure (fun b => N - D.degree b)).wf
    intro c b h
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h
    obtain ⟨_, hr, hd⟩ := Finset.mem_filter.mp hm
    have hlt := lt_of_le_of_ne (Nat.le_of_dvd (D.pos c) hd)
      (fun he => hne (D.inj c b hr he.symm))
    have hle : D.degree c ≤ N := Finset.le_sup (f := D.degree) (Finset.mem_univ c)
    change N - D.degree c < N - D.degree b
    omega
  let step := fun (b : B) (v : ∀ c, r c b → W) =>
    Y b - ∑ c ∈ (S b).attach, v c.val c.property
  let ρ := hw.fix (C := fun _ => W) step
  have hρ : D.Expansion Y ρ := by
    intro b
    change hw.fix (C := fun _ => W) step b = _
    rw [hw.fix_eq]
    exact congrArg (Y b - ·) (Finset.sum_attach (S b) ρ)
  refine ⟨ρ, hρ, fun σ hσ => funext fun b => ?_⟩
  induction b using hw.induction with
  | h b ih =>
    rw [hσ b, hρ b]
    exact congrArg (Y b - ·) (Finset.sum_congr rfl fun c hc => ih c hc)

/-- Summing over successive fibers is summing over the fiber of the composite. -/
private theorem rootSum_rootSum {A B J : Type} [Fintype A] [Fintype B]
    (p : B → A) (s : A → J) {V : Type e} [AddCommGroup V] (v : B → V) :
    rootSum s (rootSum p v) = rootSum (s ∘ p) v := by
  funext j
  unfold rootSum
  refine (Finset.sum_fiberwise_eq_sum_filter Finset.univ
    (Finset.univ.filter fun a => s a = j) p v).trans ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]

private theorem map_rootSum {A B : Type} [Fintype B] (p : B → A)
    {W : Type f} [AddCommGroup W] [Module ℝ W] {V : Type e} [AddCommGroup V] [Module ℝ V]
    (π : W →ₗ[ℝ] V) (v : B → W) : π ∘ rootSum p v = rootSum p (π ∘ v) := by
  funext a
  simp only [Function.comp_apply, rootSum, map_sum]

/-- The split recursion, descent to the base directions and compatibility of the
projected singular vectors under a further restriction. -/
theorem rootRefinement : RootRefinementStatement.{t,e,f,g} := by
  intro B K _ _ D W _ _ Y
  refine ⟨expansion_unique D Y, ?_⟩
  intro ρ hρ
  have recover : ∀ b, Y b = ∑ c ∈ D.above b, ρ c := by
    intro b
    have hb : b ∈ D.above b := by simp [RootMultiples.above]
    exact (eq_sub_iff_add_eq.mp (hρ b)).symm.trans (Finset.add_sum_erase _ ρ hb)
  refine ⟨recover, ?_⟩
  have hY : Y ∘ D.indiv = rootSum D.ray ρ := by
    funext k
    simpa [rootSum, RootMultiples.above, D.direction, D.first] using recover (D.indiv k)
  intro F _ _ _ _ _ A J _ _ p s q V _ _ π x hp h
  obtain ⟨I, Λ, fi, α, m, n, wt, hα, hsep, hm, hn, hw, hv⟩ := h
  have hx : x = rootSum s (rootSum p (π ∘ ρ)) := by
    calc
      x = rootSum q (π ∘ Y ∘ D.indiv) :=
        funext ((rootOrders.{t,e} (F := F) α m q n hα hsep hm hn).2
          x (π ∘ Y ∘ D.indiv) wt hw hv)
      _ = _ := by
        rw [hY, map_rootSum, rootSum_rootSum, rootSum_rootSum,
          show s ∘ p = q ∘ D.ray from funext hp]
  refine ⟨hx, ?_⟩
  intro C H _ u r v Z _ _ τ hu
  rw [hx, map_rootSum s τ, rootSum_rootSum u r, rootSum_rootSum s v,
    show r ∘ u = v ∘ s from funext hu]

end Langlands.Endoscopy.Weighted.Unramified
