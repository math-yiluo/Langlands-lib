import Langlands.Endoscopy.CoTempered.WeylInversions
import Langlands.Endoscopy.Classical.TitsRootActionProof

/-! # Transporting the second inversion product -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

open GenericIntertwining ClassicalTits LiftScalar ClassicalWeight ClassicalFold WeylInversions
open scoped Classical Pointwise

universe d

private theorem inversion_sets {V : Type*} [AddCommGroup V] [DecidableEq V]
    (P : Path V) (S : Finset V) (u v w : V → V) (f : V → ℂˣ)
    (h₁ : P.P₁ = S) (h₂ : P.P₂ = S) (h₃ : P.P₃ = S)
    (ha : ∀ β, P.w₁ β = u β) (hb : ∀ β, P.w₂ β = v β)
    (hab : ∀ β, w β = v (u β)) (hi : Function.Injective u)
    (hf : ∀ β ∈ S ∪ -S, f (u β) = f β) :
    (∏ β ∈ P.first, f β) = ∏ β ∈ reverses S u, f β ∧
    (∏ β ∈ P.second, f β) = ∏ β ∈ reverses S v, f β ∧
    (∏ β ∈ P.direct, f β) = ∏ β ∈ reverses S w, f β := by
  have hm : ∀ β ∈ S ∪ -S, u β ∈ S ∪ -S := by
    simpa only [h₁, h₂, ha] using P.maps₁
  have he : (S ∪ -S).image u = S ∪ -S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hy
      exact hm β hβ
    · exact (Finset.card_image_of_injective _ hi).ge
  simp only [Path.first, Path.second, Path.direct, reverses, h₁, h₂, h₃, ha, hb, hab, true_and, and_true]
  refine Finset.prod_bij (f := f) (g := f) (fun β _ => u β) ?_ (fun _ _ _ _ h => hi h) ?_ ?_
  · intro β hβ
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hβ
    exact Finset.mem_filter.mpr ⟨hm β h, h'⟩
  · intro y hy
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hy
    rw [← he] at h
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp h
    exact ⟨β, Finset.mem_filter.mpr ⟨hβ, h'⟩, rfl⟩
  · exact fun β hβ => (hf β (Finset.mem_filter.mp hβ).1).symm

private theorem no_reversals {V : Type*} [AddCommGroup V] [DecidableEq V]
    {S : Finset V} (hd : Disjoint S (-S)) {u : V → V} (hu : ∀ β, u β = β) :
    reverses S u = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro β h
  obtain ⟨_, hp, hn⟩ := Finset.mem_filter.mp h
  rw [hu] at hn
  exact Finset.disjoint_left.mp hd hp (Finset.mem_neg'.mpr hn)

private theorem move_eval {n : ℕ} (a : Signed n) (β : Weight n) (y : Lattice n) :
    move a β (a.act y) = β y := by rw [move, Signed.inverse_act_act]

private theorem move_ext {n : ℕ} {a : Signed n} {β γ : Weight n}
    (h : ∀ y, β (a.act y) = γ (a.act y)) : β = γ := by
  funext y
  simpa only [Signed.act_inverse_act] using h (a.inverse.act y)

/-- Inversion products of a stabilized parameter, expressed in the same
positive systems for both steps and their composite. -/
theorem weylInversions : WeylInversionsStatement.{d} := by
  intro k n L a b D _ B x c A hw hr ε lam h
  have ht₁ : ∀ β, B.dual.w₁ β = move a β := by
    intro β
    exact move_ext (a := a) fun y => (hw.step₁.eval β y).trans (move_eval a β y).symm
  have ht₂ : ∀ β, B.dual.w₂ β = move b β := by
    intro β
    exact move_ext (a := b) fun y => (hw.step₂.eval β y).trans (move_eval b β y).symm
  have hm : ∀ β, move (b.comp a) β = move b (move a β) := by
    intro β
    apply move_ext (a := b.comp a)
    intro y
    rw [move_eval, Coroot.act_comp, move_eval, move_eval]
  have hi : Function.Injective (move a) := by
    intro β γ hβ
    funext y
    rw [← move_eval a β y, hβ, move_eval]
  obtain ⟨e₁, e₂, e₃⟩ := inversion_sets B.dual (positiveWeights L) (move a) (move b)
    (move (b.comp a)) ε hw.first hw.middle hw.last ht₁ ht₂ hm hi h.1
  obtain ⟨l₁, l₂, l₃⟩ := inversion_sets B.reduced (labels L) a.act b.act (b.comp a).act
    lam hr.rel₁ hr.rel₂ hr.rel₃ (fun z => DFunLike.congr_fun hr.step₁ z)
    (fun z => DFunLike.congr_fun hr.step₂ z) (Coroot.act_comp b a) (Coroot.act_injective a) h.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hid : ∀ β, move (Signed.identity n) β = β := by
      intro β
      apply move_ext (a := Signed.identity n)
      intro y
      rw [move_eval, Signed.act_identity]
    have hd := B.dual.disj₁
    have hl := B.reduced.disj₁
    rw [hw.first] at hd
    rw [hr.rel₁] at hl
    simp [multiplier, lambda, epsilon, no_reversals hd hid, no_reversals hl Signed.act_identity]
  · exact congrArg₂ (fun l e : ℂˣ => l⁻¹ * e) l₁ e₁
  · exact congrArg₂ (fun l e : ℂˣ => l⁻¹ * e) l₂ e₂
  · exact congrArg₂ (fun l e : ℂˣ => l⁻¹ * e) l₃ e₃

end Langlands.Endoscopy.CoTempered
