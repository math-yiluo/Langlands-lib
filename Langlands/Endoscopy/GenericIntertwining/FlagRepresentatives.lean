import Langlands.Endoscopy.Classical.SelfDualBlocks
import Langlands.Endoscopy.GenericIntertwining.WeylProduct

/-! # Representatives for reordering two flags -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining
open SelfDualBlocks

universe g u

/-- The source and target radicals in one basis, with target coordinates
pulled back along the Weyl lift. The coarse order `q` may merge blocks. The
fine source order `s` agrees with the target order `t` inside a merged block. -/
def Lift.OrderedRadicals {G : Type g} [Group G] [TopologicalSpace G] {D E : Parabolic G}
    (w : Lift D E) (B : Subgroup G) : Prop :=
  ∃ (R : Type u) (_ : Field R) (n : ℕ) (ρ : G →* GeneralLinear n R)
    (q s t : Fin n → ℤ), Monotone q ∧
    (∀ i j, t i < t j → q i ≤ q j → s i < s j) ∧
    CellCriteria.FactorClosed ρ.range ((shape q).parabolic R)
      ((shape q).oppositeUnipotentSubgroup R) ∧
    (∀ x : G, x ∈ B ↔ ρ x ∈ (shape q).oppositeUnipotentSubgroup R) ∧
    (∀ x : G, x ∈ D.N ↔ IsUpper s (ρ x).val ∧ IsUnitDiagonal s (ρ x).val) ∧
    ∀ x : G, w.rep * x * w.rep⁻¹ ∈ E.N ↔ IsUpper t (ρ x).val ∧ IsUnitDiagonal t (ρ x).val

/-- Every integration class has a representative conjugating back into
the coarse opposite radical. -/
def FlagRepresentativesStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] {D E : Parabolic G} (w : Lift D E)
    (B : Subgroup G), Lift.OrderedRadicals.{g,u} w B → ∀ y : E.N, ∃ z : E.N,
      (Quotient.mk _ z : w.domain) = Quotient.mk _ y ∧ w.rep⁻¹ * (z : G) * w.rep ∈ B

end Langlands.Endoscopy.GenericIntertwining
