import Langlands.Endoscopy.Weighted.ToralLabel
import Langlands.Endoscopy.Nonstandard.LatticeCoefficient
import Langlands.Ngo.Nonstandard.TorusRealization

/-! # Centralizer character charts at corresponding regular points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

/-- The transported Galois action is a Levi Weyl twist of the pinned action and
the point is rational for this action. The two tests use a single chart. -/
def ToralChart {D : BasedDatum} (S : Set D.I) {Γ : Type*} [Group Γ]
    (r : Γ →* D.datum.Aut) {F : Type*} [Field F]
    (π : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* Γ)
    (X : ToralPoint D (SeparableClosure F))
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : D.X ≃ₗ[ℤ] geometricCharacters T) : Prop :=
  ∀ σ, (∃ w ∈ Subgroup.closure (D.datum.reflection '' S),
    latticeAction e σ = (w * (r (π σ)).weightEquiv).toLinearMap) ∧
    ∀ x, X (latticeAction e σ x) = σ (X x)

/-- The rational comparison intertwines the absolute Galois actions in the two charts. -/
def ToralCentralizersStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ)
    {F : Type*} [Field F] (π : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* Γ)
    (h : ToralUnits ψ (SeparableClosure F))
    (X : ToralPoint A (SeparableClosure F))
    {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U) : Prop :=
  IsUnit (Nat.card A.datum.weylGroup : SeparableClosure F) →
  ToralRegular X → ToralChart M.first ρ.first π X e →
  ToralChart M.second ρ.second π (toralTransport ψ _ h X) d →
  CompatibleTori ψ e d

end Langlands.Endoscopy.Weighted
