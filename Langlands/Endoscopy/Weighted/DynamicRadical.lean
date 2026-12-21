import Langlands.Endoscopy.Weighted.RadicalBound
import Langlands.Endoscopy.Weighted.ShiftCentralizer
import Langlands.BruhatTits.Unipotent.CocharacterContraction
import Langlands.GroupScheme.Rational.PointDecomposition
import Langlands.GroupScheme.Rational.PointTopology

/-! # The contracting radical in a rational twisted parabolic -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w s

/-- A cocharacter fixed by the action at the origin supplies a contracting
point in the twisted parabolic, in any coordinates on the Levi torsor. -/
def DynamicContractionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G),
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∀ {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
      (B : TwistedSpace (rationalPoints G) X) (b : X) (θ : G ≅ G)
      (incl : Y → X) (e : Y ≃ₜ RationalPoint.levi χ),
      B.IsTopological → (∀ g, rationalPoints.map θ.hom g = B.ad b g) → χ ≫ θ.hom = χ →
      (∀ y, incl y = B.left (e y).val b) →
      ∃ a : Fˣ, Tendsto (fun r : ℕ => (a : F) ^ r) atTop (𝓝 0) ∧
        ContractingRadical B incl (RationalPoint.unipotent χ) (cocharPoint χ a)

/-- The fixed subgroup of an equisingular automorphism meets the dynamic
radical only at the identity locally. The automorphism can vary over the fiber. -/
def DynamicIsolationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G),
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∀ {X : Type v} {Y : Type w} {C : Type s} (B : TwistedSpace (rationalPoints G) X)
      (incl : Y → X) (π : Y → C) (c : C),
      (∀ y, π y = c → ∃ σ : G ≅ G, Equisingular (Dynamic.centralizer χ) σ ∧
        ∀ g ∈ B.centralizer (incl y), rationalPoints.map σ.hom g = g) →
      IsolatedRadical B incl (RationalPoint.unipotent χ) π c

def DynamicRadicalStatement : Prop :=
  DynamicContractionStatement.{u,v,w} ∧ DynamicIsolationStatement.{u,v,w,s}

end Langlands.Endoscopy.Weighted.Unramified
