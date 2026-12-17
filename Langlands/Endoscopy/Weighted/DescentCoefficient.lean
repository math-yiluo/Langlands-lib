import Langlands.Endoscopy.Nonstandard.AnnihilatorIndex
import Langlands.Endoscopy.Nonstandard.CorootOrbit

/-! # From dual centre indices to the corrected nonstandard coefficient -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard

/-- The index expression on the right of §6.3 (20), in character coordinates. -/
noncomputable def dualIndexRatio {X : Type*} [AddCommGroup X]
    (S₁ S₂ : AddSubgroup X) (D : Subgroup (TorusPoints X)) : ℚ :=
  (D.relIndex (latticeAnnihilator S₂) : ℚ)⁻¹ * (D.relIndex (latticeAnnihilator S₁) : ℚ)

/-- Corrected (21) when the two character images are identified, on their
sum, with the projected coroot lattices. The last clause applies the
comparison to the two stable values, in the order of the paired identity. -/
def DescentCoefficientStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
    {Ω : Type*} [Fintype Ω] (_m : SimpleCorootMatching M Ω)
    (X : Type*) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] : Prop :=
  ∀ (S₁ S₂ : AddSubgroup X) (D : Subgroup (TorusPoints X))
    (e : ↥(S₁ ⊔ S₂) →+ (B.YQ ⧸ M.relations)), Function.Injective e →
    (S₁.addSubgroupOf (S₁ ⊔ S₂)).map e = M.S₁ →
    (S₂.addSubgroupOf (S₁ ⊔ S₂)).map e = M.S₂ →
    D ≤ latticeAnnihilator S₁ → D ≤ latticeAnnihilator S₂ →
    D.IsFiniteRelIndex (latticeAnnihilator S₁) → D.IsFiniteRelIndex (latticeAnnihilator S₂) →
    S₁.Commensurable S₂ ∧
    dualIndexRatio S₁ S₂ D = (relativeIndex S₁ S₂)⁻¹ ∧
    dualIndexRatio S₁ S₂ D = ρ.coefficient M ∧
    ∀ cI cJ : ℝ, cJ ≠ 0 → cI / cJ = (dualIndexRatio S₁ S₂ D : ℝ) →
      ∀ s₁ s₂ : ℂ, (cI : ℂ) * s₂ = (cJ : ℂ) * s₁ ↔ s₁ = (ρ.coefficient M : ℂ) * s₂

end Langlands.Endoscopy.Weighted
