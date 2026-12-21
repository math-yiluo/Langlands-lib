import Langlands.Endoscopy.Tempered.GradedCompactStatement

/-! # Compactness of filtration quotients in different coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix QuotientIntegration

/-- Transport line reduction through a change of coordinates and an open subgroup. -/
def GradedTransportStatement : Prop :=
  ∀ {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι] {N r : ℕ}
    {τ : _root_.RingInvo F} {ε : ℤˣ}
    (ρ : G →* (Matrix ι ι F)ˣ) (C : IsotropicFlagCoordinates H F N r τ ε)
    (f : G →* H) (T : (ι → F) ≃ₗ[F] (Fin N → F)),
    Topology.IsOpenEmbedding f → (∀ g v, T ((ρ g).val *ᵥ v) = (C.ρ (f g)).val *ᵥ T v) →
    ∀ K : Subgroup H, IsCompact (K : Set H) → C.ReducesLines K → C.B.Nondegenerate →
    (∀ z : Fin N → F, C.B z z = 0 → (∀ j : Fin N, j.val < r → z j = 0 ∧ z j.rev = 0) →
      z = 0) →
    ∀ W : ℤ → Submodule F (ι → F), (⨆ i, W i) = ⊤ → iSupIndep W →
      (∀ i j, i + j ≠ 0 → ∀ x ∈ W i, ∀ y ∈ W j, C.B (T x) (T y) = 0) →
      ∃ P : Subgroup G, (∀ g, g ∈ P ↔ (ρ g).val ∈ weightMaps W 0) ∧
        CompactSpace (LeftQuotient P)

end Langlands.Endoscopy.Tempered
