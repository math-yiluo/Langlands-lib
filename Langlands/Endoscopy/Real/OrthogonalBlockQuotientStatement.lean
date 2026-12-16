import Langlands.Endoscopy.Real.OrthogonalBlockCentralizerStatement
import Langlands.Endoscopy.Real.EvenLabelsStatement

/-! # From centralizers to the two occurrence quotients -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Packet Multiplicative

universe u v

/-- For a family without occurrence relations the only signs lost on passage
from the full centralizer coordinates to the packet quotient are zero and `z`. -/
theorem occurrence_scalar_kernel {ι : Type v} [Fintype ι] (F : GoodFamily ι)
    (h : F.relations = ⊥) (a : A ι) :
    F.centralRelations.mkQ a = 0 ↔ a = 0 ∨ a = z ι := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, GoodFamily.centralRelations,
    h, bot_sup_eq, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul ..⟩
    · exact ⟨1, one_smul ..⟩

section
variable {Γ : Type u} [Group Γ] {m : ℕ} {ρ : Γ →* full m (1 : ℂˣ)}
  {ι : Type v} [Fintype ι]

/-- Action by the indicated signs in the block coordinates. -/
def OrthogonalBlocks.ActsBy (D : OrthogonalBlocks ρ ι) (g : fullParameterCentralizer ρ)
    (a : A ι) : Prop :=
  ∀ x i, D.coord (g.val.val x) i = if a i = 0 then D.coord x i else -D.coord x i

/-- Inclusion of the special centralizer into the full centralizer. -/
def includeSpecial (ρ : Γ →* full m (1 : ℂˣ)) :
    specialParameterCentralizer ρ →* fullParameterCentralizer ρ where
  toFun g := ⟨g.val.val, g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
end

/-- The sign action and the inclusion square determine the two projections uniquely.
Both are onto, with the same scalar kernel under inclusion. -/
def OrthogonalBlockQuotientStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] {m : ℕ} (ρ : Γ →* full m (1 : ℂˣ))
    {ι : Type v} [Fintype ι] (D : OrthogonalBlocks ρ ι),
    ∃ (hz : D.family.det (z ι) = 0)
      (s : Multiplicative (ZMod 2) ≃* ℤˣ)
      (p : fullParameterCentralizer ρ →* Multiplicative (D.family.OEven hz))
      (p₀ : specialParameterCentralizer ρ →* Multiplicative (D.family.SOEven hz)),
      s (ofAdd 1) = -1 ∧ Function.Surjective p ∧ Function.Surjective p₀ ∧
      (∀ g, ∃! a, D.ActsBy g a) ∧
      (∀ g a, D.ActsBy g a → p g = ofAdd (D.family.centralRelations.mkQ a)) ∧
      (∀ g, ofAdd (D.family.evenMap hz (p₀ g).toAdd) = p (includeSpecial ρ g)) ∧
      (∀ g, s (evenProjection D.family hz (p g)) = parameterComponent ρ g) ∧
      (∀ g, p g = 1 ↔ g = 1 ∨ ∀ x, g.val.val x = -x) ∧
      (∀ g, p₀ g = 1 ↔ g = 1 ∨ ∀ x, g.val.val.val x = -x) ∧
      ∀ (r : fullParameterCentralizer ρ →* Multiplicative (D.family.OEven hz))
        (r₀ : specialParameterCentralizer ρ →* Multiplicative (D.family.SOEven hz)),
        (∀ g a, D.ActsBy g a → r g = ofAdd (D.family.centralRelations.mkQ a)) →
        (∀ g, ofAdd (D.family.evenMap hz (r₀ g).toAdd) = r (includeSpecial ρ g)) →
        r = p ∧ r₀ = p₀

end Langlands.Endoscopy.Real
