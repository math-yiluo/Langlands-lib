import Langlands.Geometry.Building.KPCentralizerCompatibility
import Langlands.GroupScheme.Rational.PointTopology
import Langlands.LocalField.FiniteExtension
import Langlands.Representation.Plancherel.RenardRepresentativeData

/-! # Rank-one Cartan representatives from a quadratic extension -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel.RenardCartan
open scoped CategoryTheory.MonObj

namespace Langlands.BruhatTits.Cartan

/-- Continuity from the spectral topology on extension units to the canonical
point topology of the centralizer. The closed inclusion supplies affineness. -/
def ContinuousCentralizerParametrization
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    (C : CentralizerDatum i) {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E]
    (e : Eˣ ≃* rationalPoints C.Z) : Prop :=
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : IsClosedImmersion C.j.hom.hom.left := C.isClosedSubgroup
  letI : IsAffine C.Z.X.left := isAffine_of_isAffineHom C.j.hom.hom.left
  letI : TopologicalSpace (rationalPoints C.Z) := rationalPointTopology F C.Z.X
  letI := LocalField.FiniteExtension.normedField F E
  Continuous e

/-- Compatibility of scalar units in an extension with the specified split copy of `𝔾ₘ`. -/
def RespectsSplitScalars {F : Type u} [Field F]
    {Z : GroupScheme (Spec (CommRingCat.of F))}
    (s : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ Z)
    {E : Type v} [Field E] [Algebra F E] (e : Eˣ ≃* rationalPoints Z) : Prop :=
  ∀ t : Fˣ, e (Units.map (algebraMap F E).toMonoidHom t) =
    rationalPoints.map s ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm t)

/-- For the roots `±2` and identity cocharacter, a quadratic norm of order one
provides the second representative. The split dominant part consists precisely
of the nonnegative powers of the scalar uniformizer. -/
def RamifiedQuadraticTransversalStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom],
    IsConnectedReductive G →
    ∀ i : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G, IsMaximalSplitTorus i →
    relativeRoots i = {Gm.powerHom (Spec (CommRingCat.of F)) 2,
      Gm.powerHom (Spec (CommRingCat.of F)) (-2)} →
    ∀ (C : CentralizerDatum i) (E : Type v) [Field E] [Algebra F E]
      [Algebra.IsQuadraticExtension F E] (e : Eˣ ≃* rationalPoints C.Z),
    ContinuousCentralizerParametrization C e → RespectsSplitScalars C.s e →
    ∀ w : Eˣ, FML.ord F (Algebra.norm F (w : E)) = 1 →
    let S := Gm (Spec (CommRingCat.of F))
    let ν : cocharacterLattice S := 𝟙 S
    let D := dominantCentralizer i ν C.s C.bijective
    IsChamberCompatibleTransversal C.s (positiveRelativeRoots i ν) D {1, e w} ∧
      (C0 S C.s : Set (rationalPoints C.Z)) ∩ D =
        Set.range (fun n : ℕ => e (Units.map (algebraMap F E).toMonoidHom
          (SplitTorusValuation.uniformizerUnit F ^ n)))

end Langlands.BruhatTits.Cartan
