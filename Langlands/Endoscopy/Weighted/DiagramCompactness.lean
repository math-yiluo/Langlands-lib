import Langlands.Endoscopy.Weighted.DiagramGeometricClass
import Langlands.Endoscopy.Weighted.TwistedJordan
import Langlands.Galois.Local.SeparableInertiaDefinitions
import Langlands.GroupScheme.AffinePointTopology

/-! # Compactness through the matching torus equation -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u v w r

/-- Compactness of an ordinary positive power of the twisted coordinate
implies compactness on the endoscopic side. The power can also be tested
in a compatible realization. Prime-to-residue-characteristic torsion of
the twisted coordinate and the endoscopic element are equivalent. -/
def DiagramCompactnessStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v},
    let A := CommAlgCat.of F (SeparableClosure F)
    letI : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
    letI : TopologicalSpace (D.G.affinePoints A) := D.G.affinePointsTopologicalSpace A
    letI : TopologicalSpace (D.H.affinePoints A) := D.H.affinePointsTopologicalSpace A
    ∀ {B : TwistedSpace (D.G.affinePoints A) X} (O : DiagramOrigin Z B)
      (gamma : D.H.affinePoints A) (δ : X), O.GeometricPair gamma δ →
    let y := diagramTwistedCoordinate B O.δ δ
    (∀ m : ℕ, 0 < m → ∀ x : D.G.affinePoints A, y ^ m = SemidirectProduct.inl x →
      IsCompactElement x → IsCompactElement gamma) ∧
    (DiagramTorsion (residueChar F) y ↔ DiagramTorsion (residueChar F) gamma) ∧
    ∀ {J : Type w} [Group J] [TopologicalSpace J],
      (∀ {R : Type r} [Group R] [TopologicalSpace R]
        (i : R →* J) (f : R →* D.G.affinePoints A), IsClosedEmbedding i → Continuous f →
        ∀ (z : J) (m : ℕ), 0 < m → ∀ x : R, z ^ m = i x →
          y ^ m = SemidirectProduct.inl (f x) →
          IsCompactElement z → IsCompactElement gamma) ∧
      (∀ (i : D.G.affinePoints A →* J) (k : X → J), TwistedRealization B i k →
        IsOfFinOrder (k O.δ) → IsCompactElement (k δ) → IsCompactElement gamma)


end Langlands.Endoscopy.Weighted
