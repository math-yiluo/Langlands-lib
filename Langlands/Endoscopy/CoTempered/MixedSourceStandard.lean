import Langlands.Endoscopy.CoTempered.MixedSourceConjugation
import Langlands.Endoscopy.Classification.AubertLeviHaar
import Langlands.Representation.Aubert.General.RationalPointFamily

/-! # Ordinary source cuts in standard rational coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PrincipalCuts MixedSourceLevis
open Langlands.GroupScheme Aubert.General Aubert.General.RationalPointFamily
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
universe g r

namespace MixedSourceLevis

/-- Identify the three subgroups of an ordinary cut with one standard
parabolic, its Levi and its unipotent radical in rational coordinates. -/
inductive StandardCut {L : LocalGroup.{g}} (P : Ordinary.{g,r} L)
    (F : Type g) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Prop where
  | ofEquiv {G : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
      (hG : IsConnectedReductive G) {T : CommGroupScheme (Spec (CommRingCat.of F))}
      (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
      (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν) (I : Finset (SimpleRoot i ν))
      (e : (connected L).X ≃ₜ* rationalPoints G)
      (hP : ∀ x, x ∈ P.P ↔ e x ∈ parabolic i ν I)
      (hM : ∀ x, x ∈ P.M ↔ e x ∈ levi i ν I)
      (hU : ∀ x, x ∈ P.U ↔ e x ∈ unipotent i ν I) : StandardCut P F

end MixedSourceLevis

/-- Two ordinary hypotheses for the mixed source follow from standard
parabolic coordinates, with no representation-specific data. -/
def MixedSourceStandardStatement : Prop :=
  ∀ {L : LocalGroup.{g}} (P : Ordinary.{g,r} L) (F : Type g)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
    StandardCut P F → PreservesLength P ∧ P.levi.ReductivePoints F

#check MixedSourceStandardStatement
end Langlands.Endoscopy.CoTempered
