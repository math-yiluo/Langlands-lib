import Langlands.Endoscopy.Weighted.TwistedJordan
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.Endoscopy.TwistedSpaceChart

/-! # The support of the twisted unit along a Jordan orbit -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

universe u v w

/-- Extraction in the unit and the two membership tests after conjugation.
On the centralizer of `η` only the test on the unipotent part remains. -/
def JordanSupportStatement : Prop :=
  ∀ (p : ℕ), 0 < p →
    ∀ {G : Type u} {X : Type v} {H : Type w}
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group H] [TopologicalSpace H]
      (B : TwistedSpace G X) (U : TwistedUnit B) (i : G →* H) (j : X → H),
      TwistedRealization B i j →
      ∀ (δ η : X) (u : G), IsTwistedJordan p B j δ η u →
        (U.test B δ ≠ 0 → HasPrimeToPowerIn p (j δ) (U.K.map i) →
          u ∈ U.K ∧ U.test B η ≠ 0) ∧
        (U.test B η ≠ 0 → ∀ x : G,
          (U.test B (B.conj x δ) ≠ 0 ↔ x⁻¹ * B.ad η x ∈ U.K ∧ x⁻¹ * u * x ∈ U.K) ∧
          (x ∈ B.centralizer η → U.test B (B.conj x δ) =
            (U.K : Set G).indicator (fun _ => (1 : ℂ)) (x⁻¹ * u * x)))

end Langlands.Endoscopy.Weighted
