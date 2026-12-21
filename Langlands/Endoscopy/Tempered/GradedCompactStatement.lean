import Langlands.Endoscopy.Tempered.WeightFiltrationStatement
import Langlands.Group.LeftQuotient

/-! # Compactness of the quotient by a weight filtration stabilizer -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix QuotientIntegration

/-- Straightening isotropic lines by a compact subgroup yields a compact
quotient by the subgroup preserving the grading filtration. -/
def GradedCompactStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {F : Type} [Field F] {N r : ℕ} {τ : _root_.RingInvo F} {ε : ℤˣ}
    (C : IsotropicFlagCoordinates G F N r τ ε) (K : Subgroup G),
    IsCompact (K : Set G) → C.ReducesLines K → C.B.Nondegenerate →
    (∀ z : Fin N → F, C.B z z = 0 → (∀ j : Fin N, j.val < r → z j = 0 ∧ z j.rev = 0) →
      z = 0) →
    ∀ W : ℤ → Submodule F (Fin N → F), (⨆ i, W i) = ⊤ → iSupIndep W →
      (∀ i j, i + j ≠ 0 → ∀ x ∈ W i, ∀ y ∈ W j, C.B x y = 0) →
      ∃ P : Subgroup G, (∀ g, g ∈ P ↔ (C.ρ g).val ∈ weightMaps W 0) ∧
        CompactSpace (LeftQuotient P)

end Langlands.Endoscopy.Tempered
