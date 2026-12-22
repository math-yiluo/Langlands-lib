import Langlands.Endoscopy.Weighted.DiagramFixedIsogeny
import Langlands.Endoscopy.Weighted.TwistedJordan
import Langlands.Galois.Local.SeparableInertiaDefinitions
import Langlands.GroupScheme.AffinePointTopology

/-! # A rational lift of the unipotent factor through the fixed torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u

/-- Lift a compact topologically unipotent rational point through the
restriction of the quotient to the neutral fixed torus. A prime-to-`p`
root can be taken inside the compact cyclic closure itself. -/
def DiagramPowerLiftStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {H : GroupScheme (Spec (CommRingCat.of F))}, IsConnectedReductive H →
    ∀ {S U W : CommGroupScheme (Spec (CommRingCat.of F))}
      (b : U.toGrp ⟶ H) (β : Aut S.toGrp) (w : W.toGrp ⟶ S.toGrp) (π : S.toGrp ⟶ U.toGrp),
    IsMaximalTorus b → IsTorus S.toGrp → IsTorus W.toGrp → IsConnectedFixed β w →
    let A := CommAlgCat.of F (SeparableClosure F)
    letI : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
    letI : TopologicalSpace (H.affinePoints A) := H.affinePointsTopologicalSpace A
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    IsDiagramQuotient (SeparableClosure F) β (affinePointsTarget S.toGrp π A) →
    ∀ m : ℕ, 0 < m → (residueChar F).Coprime m → β ^ m = 1 →
    ∀ u₀ : H.affinePoints A, u₀ ∈ (affinePointsTarget U.toGrp b A).range →
    (∀ σ : Γ, σ • u₀ = u₀) → IsCompactElement u₀ → IsTopUnipotent (residueChar F) u₀ →
    (∃ t ∈ closure (Subgroup.zpowers u₀ : Set (H.affinePoints A)), t ^ m = u₀) ∧
    ∃ x : affinePoints W.toGrp A, (∀ σ : Γ, σ • x = x) ∧
      affinePointsTarget W.toGrp (w ≫ π ≫ b) A x = u₀


end Langlands.Endoscopy.Weighted
