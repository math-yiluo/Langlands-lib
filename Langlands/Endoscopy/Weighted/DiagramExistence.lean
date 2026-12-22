import Langlands.Endoscopy.Weighted.DiagramRemoval
import Langlands.Endoscopy.Weighted.DiagramWeylMove

/-! # Rational diagrams for regular matching pairs -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe v

/-- On the regular locus the rational points of the geometric matching
class are precisely the points joined by a rational diagram. In the
compact case a diagram is therefore necessary already at the torsion
factor, even for a match defined by the geometric torus equation. -/
def DiagramExistenceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F},
    D.HasPinning → HasFixedRegularDirection D.t D.α →
    ∀ {Z : DiagramCentralCocycle D} {X : Type v},
    let A := CommAlgCat.of F (SeparableClosure F)
    letI : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
    letI : TopologicalSpace (D.H.affinePoints A) := D.H.affinePointsTopologicalSpace A
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    ∀ {B : TwistedSpace (D.G.affinePoints A) X} (O : DiagramOrigin Z B)
      (gamma : D.H.affinePoints A),
    Z.RationalH gamma →
    IsMulCommutative (Subgroup.centralizer ({gamma} : Set (D.H.affinePoints A))) →
    (∀ δ, Z.Rational ((B.chart O.δ).symm δ) → IsMulCommutative (B.centralizer δ) →
      (O.GeometricPair gamma δ ↔ δ ∈ O.diagramLocus gamma)) ∧
    ∀ (u₀ ε : D.H.affinePoints A), gamma = u₀ * ε → Commute u₀ ε →
    IsCompactElement gamma → (∀ σ : Γ, σ • u₀ = u₀) →
    IsTopUnipotent (residueChar F) u₀ → DiagramTorsion (residueChar F) ε →
    O.diagramLocus ε = ∅ →
    {δ | Z.Rational ((B.chart O.δ).symm δ) ∧ IsMulCommutative (B.centralizer δ) ∧
      O.GeometricPair gamma δ} = ∅


end Langlands.Endoscopy.Weighted
