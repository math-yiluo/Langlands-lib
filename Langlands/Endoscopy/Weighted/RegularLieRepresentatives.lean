import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.Weighted.StableToralClass
import Langlands.Endoscopy.Weighted.SimplyConnectedOrbits

/-! # Finite representatives for rational Lie classes with torus stabilizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open RationalLie GeometricLie StableOrbit
open scoped _root_.CategoryTheory.MonObj

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

/-- The rational classes inside the geometric orbit of `x`. -/
abbrev lieClassIndices (x : Space G) :=
  RationalClasses (Points K G) (extend K G x)

/-- Descend the endpoint of the chosen transporter for a rational class. -/
def lieClassPoint [LocallyOfFiniteType G.X.hom] [IsGalois F K] (x : Space G)
    (c : lieClassIndices K G x) : Space G :=
  endpoint K G x (classTransporter (Points K G) (extend K G x) c)

/-- The class quotient is finite over a characteristic zero nonarchimedean
local field if the full Lie-element centralizer is a maximal torus. -/
def RegularLieRepresentativesStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (x : Space G),
    (∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j ∧ (Lie.elementCentralizer G x.toMul).IsRepresentedBy j) →
    Finite (lieClassIndices K G x) ∧
      LieOrbitRepresentatives (rationalPoints G) {y | LieConjugateOver K x y}
        (lieClassPoint K G x)

end Langlands.Endoscopy.Weighted
