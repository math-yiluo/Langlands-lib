import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FieldSimp

/-! # Multiplicities of lifted components on a finite set of labels -/

noncomputable section
open scoped Classical
set_option autoImplicit false

universe u v w t r

namespace Langlands.Stabilization.Geometric.Descent

variable {C : Type u} {D : Type v} {Z : Type w} {A : Type t} {I : Type r}
  [Group C] [Group D] [Group Z] (ρ : D →* Equiv.Perm A)

/-- Components fixing a label under the given permutation representation. -/
def componentStabilizer (a : A) : Subgroup D :=
  letI := MulAction.compHom A ρ
  MulAction.stabilizer D a

theorem mem_componentStabilizer (a : A) (d : D) :
    d ∈ componentStabilizer ρ a ↔ ρ d a = a := Iff.rfl

/-- Central translations obtained from components preserving the unipotent label. -/
def centralLabelStabilizer (δ : D →* Z) (a : A) : Subgroup Z :=
  (δ.comp (componentStabilizer ρ a).subtype).range

theorem mem_centralLabelStabilizer (δ : D →* Z) (a : A) (z : Z) :
    z ∈ centralLabelStabilizer ρ δ a ↔ ∃ d, ρ d a = a ∧ δ d = z := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d, d.property, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨⟨d, hd⟩, rfl⟩

/-- Restricting the component sequence to the stabilizer preserves exactness
at the middle term, with the indicated image in the central group. -/
theorem componentStabilizer_card (e : C →* D) (δ : D →* Z)
    (he : Function.Injective e) (hδ : δ.ker = e.range) (a : A) :
    Nat.card (componentStabilizer (ρ.comp e) a) * Nat.card (centralLabelStabilizer ρ δ a) =
      Nat.card (componentStabilizer ρ a) := by
  let p := δ.comp (componentStabilizer ρ a).subtype
  let f : componentStabilizer (ρ.comp e) a → p.ker := fun c =>
    ⟨⟨e c, c.property⟩, show e c ∈ δ.ker from by rw [hδ]; exact ⟨c, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b c h
      exact Subtype.ext (he (congrArg (fun d : p.ker => d.val.val) h))
    · rintro ⟨⟨d, hd⟩, hp⟩
      obtain ⟨c, rfl⟩ := show d ∈ e.range by rw [← hδ]; exact hp
      exact ⟨⟨c, hd⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf)]
  exact Subgroup.card_ker_mul_card_range p

variable [Finite D]

/-- Finite orbit for a specified action of a component group. -/
def componentOrbit (a : A) : Finset A :=
  (Set.finite_range fun d => ρ d a).toFinset

theorem mem_componentOrbit (a b : A) : b ∈ componentOrbit ρ a ↔ ∃ d, ρ d a = b :=
  Set.Finite.mem_toFinset _

theorem componentOrbit_card (a : A) :
    (componentOrbit ρ a).card * Nat.card (componentStabilizer ρ a) = Nat.card D := by
  let _ := MulAction.compHom A ρ
  unfold componentOrbit
  rw [← Set.ncard_eq_toFinset_card _ (Set.finite_range fun d => ρ d a), ← Nat.card_coe_set_eq]
  exact (Nat.card_prod (MulAction.orbit D a) (MulAction.stabilizer D a)).symm.trans
    (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup D a))

theorem componentOrbit_mass (e : C →* D) (δ : D →* Z)
    (he : Function.Injective e) (hδ : δ.ker = e.range) (a : A) (f : A → ℂ)
    (hf : ∀ d, f (ρ d a) = f a) :
    (Nat.card (centralLabelStabilizer ρ δ a) : ℂ)⁻¹ *
      ((Nat.card (componentStabilizer (ρ.comp e) a) : ℂ)⁻¹ * f a) =
    (Nat.card D : ℂ)⁻¹ * ∑ b ∈ componentOrbit ρ a, f b := by
  have hc : (Nat.card (componentStabilizer ρ a) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hd : (Nat.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcard := congrArg (Nat.cast : ℕ → ℂ) (componentOrbit_card ρ a)
  rw [Nat.cast_mul] at hcard
  have hs : ∑ b ∈ componentOrbit ρ a, f b = (componentOrbit ρ a).card * f a := by
    rw [Finset.sum_congr rfl (g := fun _ => f a) (fun b hb => by
      obtain ⟨d, rfl⟩ := (mem_componentOrbit ρ a b).mp hb
      exact hf d), Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, ← mul_inv_rev, ← Nat.cast_mul, componentStabilizer_card ρ e δ he hδ, hs,
    ← mul_assoc]
  congr 1
  field_simp
  exact hcard.symm.trans (mul_comm _ _)

/-- Regroup over one representative for each orbit meeting the support of `f` in `s`.
The representatives may also include orbits on which `f` vanishes. -/
theorem componentOrbit_sum (e : C →* D) (δ : D →* Z)
    (he : Function.Injective e) (hδ : δ.ker = e.range) (s : Finset A) (l : Finset I)
    (r : I → A) (f : A → ℂ)
    (hs : ∀ i ∈ l, ∀ d, ρ d (r i) ∈ s)
    (hi : ∀ i ∈ l, ∀ j ∈ l, ∀ d, ρ d (r i) = r j → i = j)
    (hcover : ∀ a ∈ s, f a ≠ 0 → ∃ i ∈ l, ∃ d, ρ d (r i) = a)
    (hf : ∀ i ∈ l, ∀ d, f (ρ d (r i)) = f (r i)) :
    (∑ i ∈ l, (Nat.card (centralLabelStabilizer ρ δ (r i)) : ℂ)⁻¹ *
      ((Nat.card (componentStabilizer (ρ.comp e) (r i)) : ℂ)⁻¹ * f (r i))) =
      (Nat.card D : ℂ)⁻¹ * ∑ a ∈ s, f a := by
  let t := fun i => componentOrbit ρ (r i)
  have hsub : l.biUnion t ⊆ s := by
    intro b hb
    obtain ⟨i, hli, hbi⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨d, rfl⟩ := (mem_componentOrbit ρ (r i) b).mp hbi
    exact hs i hli d
  have hdis : (l : Set I).PairwiseDisjoint t := by
    intro i hli j hlj hij
    apply Finset.disjoint_left.mpr
    intro b hbi hbj
    obtain ⟨d, rfl⟩ := (mem_componentOrbit ρ (r i) b).mp hbi
    obtain ⟨g, hg⟩ := (mem_componentOrbit ρ (r j) _).mp hbj
    apply hij (hi i hli j hlj (g⁻¹ * d) _)
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← hg]
    exact (ρ g).symm_apply_apply _
  have heq : ∑ a ∈ l.biUnion t, f a = ∑ a ∈ s, f a := by
    apply Finset.sum_subset hsub
    intro a ha hn
    by_contra hne
    obtain ⟨i, hli, d, hd⟩ := hcover a ha hne
    exact hn (Finset.mem_biUnion.mpr ⟨i, hli, (mem_componentOrbit ρ (r i) a).mpr ⟨d, hd⟩⟩)
  rw [← heq, Finset.sum_biUnion hdis, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hli => componentOrbit_mass ρ e δ he hδ (r i) f (hf i hli)

end Langlands.Stabilization.Geometric.Descent
