import Langlands.Endoscopy.Weighted.StandardCorootPair

/-! # A common Levi face from an adapted first base -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard

/-- The Levi consists exactly of the coroots spanned by the simple coroots it contains. -/
def StandardLeviCoroots (A : BasedDatum) (S : Set A.I) : Prop :=
  ∀ i, i ∈ S ↔ ratMap A.Y (A.datum.coroot i) ∈
    Submodule.span ℚ (A.coroots (A.simple ∩ S))

/-- A face in the closed chamber of the first system. -/
def LeviCorootFace (A : BasedDatum) (S : Set A.I) : Prop :=
  ∃ q : A.YQ →ₗ[ℚ] ℚ, (∀ y ∈ A.coroots A.simple, 0 ≤ q y) ∧
    ∀ i, i ∈ S ↔ q (ratMap A.Y (A.datum.coroot i)) = 0

/-- The rational span and face criteria agree. Under a positive based
correspondence it suffices to adapt the first base to the first Levi. -/
def StandardCorootFaceStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ) : Prop :=
  (StandardLeviCoroots A M.first ↔ LeviCorootFace A M.first) ∧
  ∀ j : A.I ≃ B.I, j '' A.simple = B.simple →
    (∀ i ∈ A.simple, ∃ k : ℚ, 0 < k ∧
      ψ.push (ratMap A.Y (A.datum.coroot i)) = k • ratMap B.Y (B.datum.coroot (j i))) →
    (StandardLeviCoroots A M.first ↔ StandardCorootPair M)

end Langlands.Endoscopy.Weighted
