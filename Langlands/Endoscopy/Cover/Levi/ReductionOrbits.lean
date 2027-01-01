import Langlands.Endoscopy.Cover.Levi.Reduction
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Orbits and quadratic transfer for a signed reduction -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open scoped Classical

universe u v w

namespace AdmissibleSet

variable {Γ : Type u} [Group Γ] {R : Type v} [Finite R] (D : AdmissibleSet Γ R)

/-- The stabilizer of the index alone. -/
def indexFix (a : R) : Subgroup Γ := (MulAction.stabilizer (Equiv.Perm R) a).comap D.act

/-- The stabilizer of the unordered pair. -/
def pairFix (a : R) : Subgroup Γ where
  carrier := {s | D.act s a = a ∨ D.act s a = D.neg a}
  one_mem' := by simp
  mul_mem' {s t} hs ht := by
    simp only [Set.mem_ofPred_eq, map_mul, Equiv.Perm.mul_apply] at *
    rcases ht with h | h <;> rcases hs with g | g <;> simp [h, D.commute, g, D.invol a]
  inv_mem' {s} hs := by
    rcases hs with h | h
    · exact Or.inl ((D.indexFix a).inv_mem (x := s) h)
    · right
      apply (D.act s).injective
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, D.commute, h, D.invol]
      rfl

/-- Transfer with representatives `1, τ` to the abelianized index stabilizer.
For an exchanging element the transfer word is its square. -/
def IsPairTransfer (a : R) (t : D.pairFix a →* Abelianization (D.indexFix a)) : Prop :=
  ∀ τ, D.act τ a = D.neg a → ∀ s : D.pairFix a,
    ∃ x : D.indexFix a, x.val = (if D.act s.val a = a then s.val * (τ * s.val * τ⁻¹)
      else s.val * s.val) ∧ t s = Abelianization.of x

namespace Reduction

variable {D} {A : Type w} [Finite A] {E : AdmissibleSet Γ A} (π : Reduction D E)

/-- The part of the ordinary orbit lying over the same target index. -/
def orbitFiber (a : R) : Finset R :=
  (Set.toFinite {r | π r = π a ∧ ∃ s, D.act s a = r}).toFinset

@[simp] theorem mem_orbitFiber (a r : R) :
    r ∈ π.orbitFiber a ↔ π r = π a ∧ ∃ s, D.act s a = r := Set.Finite.mem_toFinset _

/-- Representatives for the left cosets of a subgroup inside another one. -/
def IsTransversal (H J : Subgroup Γ) (U : Finset Γ) : Prop :=
  (∀ s ∈ U, s ∈ J) ∧ ∀ t ∈ J, ∃! s, s ∈ U ∧ s⁻¹ * t ∈ H

/-- One automorphism above each index of the orbit fibre. -/
def normReps (a : R) : Finset Γ :=
  (π.orbitFiber a).attach.image fun r =>
    ((π.mem_orbitFiber a r.val).mp r.property).2.choose

end Reduction
end AdmissibleSet

open AdmissibleSet AdmissibleSet.Reduction

/-- Orbit representatives, the index and pair stabilizer square, and transfer
in Kaletha, Fact 5.3.1 and Lemma 5.3.2. -/
def ReductionOrbitsStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] {R : Type v} {A : Type w} [Finite R] [Finite A]
    {D : AdmissibleSet Γ R} {E : AdmissibleSet Γ A} (π : Reduction D E),
    (∀ (b : A) (U : Finset R), (∀ a ∈ U, π a = b) →
      ((∀ r, π r = b → ∃! a, a ∈ U ∧ ∃ s ∈ E.indexFix b, D.act s a = r) ↔
       (∀ r, (∃ g, E.act g b = π r) → ∃! a, a ∈ U ∧ ∃ s, D.act s a = r))) ∧
    ∀ a,
    ∃ (hi : D.indexFix a ≤ E.indexFix (π a)) (hp : D.pairFix a ≤ E.pairFix (π a)),
      IsTransversal (D.indexFix a) (E.indexFix (π a)) (π.normReps a) ∧
      (∀ U, IsTransversal (D.indexFix a) (E.indexFix (π a)) U ↔
        Set.BijOn (fun s => D.act s a) ↑U ↑(π.orbitFiber a)) ∧
      D.indexFix a = D.pairFix a ⊓ E.indexFix (π a) ∧
      (D.Symmetric a → E.Symmetric (π a) ∧
        (∀ s ∈ E.pairFix (π a), ∃ t ∈ D.pairFix a, ∃ u ∈ E.indexFix (π a), s = t * u) ∧
        (∀ U, IsTransversal (D.indexFix a) (E.indexFix (π a)) U →
          IsTransversal (D.pairFix a) (E.pairFix (π a)) U) ∧
        ∃ t t', D.IsPairTransfer a t ∧ E.IsPairTransfer (π a) t' ∧
          (Abelianization.map (Subgroup.inclusion hi)).comp t =
            t'.comp (Subgroup.inclusion hp))

end Langlands.Endoscopy.Cover
