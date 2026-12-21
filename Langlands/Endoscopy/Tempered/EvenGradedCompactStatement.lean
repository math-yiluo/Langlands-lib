import Langlands.Endoscopy.Tempered.GradedCompactStatement
import Langlands.Endoscopy.Generic.EvenOrbit
import Langlands.LocalField.Definitions

/-! # Compactness of even special orthogonal filtration quotients -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open _root_.Matrix QuotientIntegration Tempered Generic

/-- Self-dual gradings yield cocompact filtration stabilizers in the even group. -/
def EvenGradedCompactStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : PadicField.{0} p} (T : K.TopologicalData),
    let F := K.Carrier
    letI := T.topology
    ∀ (m : ℕ) (d : Fˣ) (W : ℤ → Submodule F (Index m → F)),
    (⨆ i, W i) = ⊤ → iSupIndep W →
    (∀ i j, i + j ≠ 0 → ∀ x ∈ W i, ∀ y ∈ W j, x ⬝ᵥ gram m d *ᵥ y = 0) →
      ∃ P : Subgroup (evenPoints m d), (∀ g, g ∈ P ↔ g.val.val ∈ weightMaps W 0) ∧
        CompactSpace (LeftQuotient P)

end Langlands.Endoscopy.EvenOrthogonal
