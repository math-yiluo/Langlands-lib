import Langlands.Endoscopy.Nonstandard.LatticeCoefficient
import Langlands.Group.CharacterAnnihilator

/-! # The character indices in Waldspurger's corrected formula after (20) -/

noncomputable section

namespace Langlands.Endoscopy.Nonstandard

/-- Complex points of the torus with character lattice `X`. -/
abbrev TorusPoints (X : Type*) [AddCommGroup X] := Multiplicative X →* ℂˣ

variable {X : Type*} [AddCommGroup X]

/-- The common kernel of all characters in `S`. -/
abbrev latticeAnnihilator (S : AddSubgroup X) : Subgroup (TorusPoints X) :=
  HarishChandraSchwartz.characterAnnihilator S.toSubgroup

/-- The preimage of the torsion in `X/S`. -/
def latticeSaturation (S : AddSubgroup X) : AddSubgroup X where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ S}
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, mul_comm m n, mul_smul, mul_comm n m, mul_smul]
    exact S.add_mem (S.nsmul_mem hx n) (S.nsmul_mem hy m)
  neg_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [smul_neg]; exact S.neg_mem hx⟩

/-- Restriction to `B` identifies the quotient of annihilators with the dual of `B/A`. -/
def AnnihilatorQuotientStatement (X : Type*) [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] : Prop :=
  ∀ A B : AddSubgroup X, A ≤ B → A.IsFiniteRelIndex B →
    let K := latticeAnnihilator A
    let L := latticeAnnihilator B
    let Q := B ⧸ A.addSubgroupOf B
    L ≤ K ∧ L.IsFiniteRelIndex K ∧
    (∃ e : (K ⧸ L.subgroupOf K) ≃* TorusPoints Q, ∀ t : K, ∀ b : B,
      e (QuotientGroup.mk t) (Multiplicative.ofAdd (QuotientAddGroup.mk b)) =
        t.val (Multiplicative.ofAdd b.val)) ∧
    L.relIndex K = Nat.card (TorusPoints Q) ∧
    Nat.card (TorusPoints Q) = A.relIndex B

/-- The right side of (20) in printed order, its ratio form and the corrected index. -/
def annihilatorIndexFormula (S₁ S₂ : AddSubgroup X) (D : Subgroup (TorusPoints X)) : Prop :=
  let i₁ := (D.relIndex (latticeAnnihilator S₁) : ℚ)
  let i₂ := (D.relIndex (latticeAnnihilator S₂) : ℚ)
  i₂⁻¹ * i₁ = i₁ / i₂ ∧ i₁ / i₂ = relativeIndex S₂ S₁ ∧
    relativeIndex S₂ S₁ = (relativeIndex S₁ S₂)⁻¹

/-- Waldspurger §6.3, from (20) to the first equality on p. 171 with Errata §1. -/
def AnnihilatorIndexStatement (X : Type*) [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] : Prop :=
  ∀ S₁ S₂ : AddSubgroup X, S₁.Commensurable S₂ →
    ∀ D : Subgroup (TorusPoints X), D ≤ latticeAnnihilator S₁ → D ≤ latticeAnnihilator S₂ →
      D.IsFiniteRelIndex (latticeAnnihilator S₁) → D.IsFiniteRelIndex (latticeAnnihilator S₂) →
      annihilatorIndexFormula S₁ S₂ D

/-- The shared saturation supplies a common denominator subgroup. -/
def AnnihilatorSaturationStatement (X : Type*) [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] : Prop :=
  ∀ S₁ S₂ : AddSubgroup X, S₁.Commensurable S₂ →
    let T := latticeSaturation S₁
    let D := latticeAnnihilator T
    T = latticeSaturation S₂ ∧
    S₁ ≤ T ∧ S₂ ≤ T ∧ S₁.IsFiniteRelIndex T ∧ S₂.IsFiniteRelIndex T ∧
    D ≤ latticeAnnihilator S₁ ∧ D ≤ latticeAnnihilator S₂ ∧
    D.IsFiniteRelIndex (latticeAnnihilator S₁) ∧ D.IsFiniteRelIndex (latticeAnnihilator S₂) ∧
    D.relIndex (latticeAnnihilator S₁) = S₁.relIndex T ∧
    D.relIndex (latticeAnnihilator S₂) = S₂.relIndex T ∧
    annihilatorIndexFormula S₁ S₂ D

/-- In rank one the corrected value is two thirds. -/
def AnnihilatorIndexIntStatement : Prop :=
  let S₁ := AddSubgroup.zmultiples (2 : ℤ)
  let S₂ := AddSubgroup.zmultiples (3 : ℤ)
  let D := latticeAnnihilator (latticeSaturation S₁)
  S₁.Commensurable S₂ ∧ latticeSaturation S₁ = ⊤ ∧ latticeSaturation S₂ = ⊤ ∧
  D = ⊥ ∧ D.relIndex (latticeAnnihilator S₁) = 2 ∧ D.relIndex (latticeAnnihilator S₂) = 3 ∧
  annihilatorIndexFormula S₁ S₂ D ∧ relativeIndex S₁ S₂ = 3 / 2 ∧ relativeIndex S₂ S₁ = 2 / 3

end Langlands.Endoscopy.Nonstandard
