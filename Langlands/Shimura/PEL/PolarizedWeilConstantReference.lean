import Langlands.Shimura.PEL.HarrisTaylorCMDvrGenericTransport
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalLiftChangeOfReduction
import Langlands.AbelianScheme.RationalActionBasisLift

/-! # The constant polarized reference and its reduction -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 5000000
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.PolarizedWeilLevel

variable (P : Prerequisites.{0})
  {D : Type} [Ring D] [Algebra ℚ D] [StarRing D]
  {T S Q : Scheme.{0}} [QuasiSeparatedSpace T] [QuasiSeparatedSpace S] [QuasiSeparatedSpace Q]

local notation "PObj" X => PolarizedAction P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality X D

/-- The actual polarized action pulls back along a surjective base map.
Faithfulness of the algebra action follows from rational homomorphism rigidity. -/
def polarizedPullbackSurjective (b : S ⟶ T) [Surjective b] (Y : PObj T) : PObj S := by
  let B := Y.actionObj.abelianScheme
  let W := Y.dualWitness P
  let W' := W.pullback P b
  let add := relativeDualSchemeMapAdditivity P.preservation P.stability S _ _ W'.hasDual W'.hasDual
  refine { actionObj := (RationalAlgebraAction.pullback b).obj Y.actionObj
           hasDual := W'.hasDual
           geometry := W'.geometry
           inversePoincare := W'.inverseBundle
           evaluation := W'.evaluation
           dualEndAdditivity := add
           polarization := W.pullbackMap P b W' Y.polarization
           isPolarization := ?_
           faithful := fun _ _ h => Y.faithful ((rationalBaseChangeEndRangeEquiv b B).injective (Subtype.ext h))
           involutionCompatible := ?_ }
  · exact P.polarizationBaseChange P.preservation P.square P.universality P.stability
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility
      T S b B W.hasDual W.geometry W.inverseBundle W.evaluation W'.hasDual W'.geometry
      W'.inverseBundle W'.evaluation Y.polarization Y.isPolarization
  · have h := IsInvolutionCompatible.baseChange_of_naturality P.preservation P.stability
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.universality
      P.compatibility b B W.hasDual W.geometry W.inverseBundle W.evaluation W'.hasDual W'.geometry
      W'.inverseBundle W'.evaluation Y.dualEndAdditivity add dualAbelianBaseChangeNaturality
      Y.involutionCompatible
    change IsInvolutionCompatible P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability W'.hasDual add W'.inverseBundle W'.evaluation W'.geometry
      ((rationalBaseChangeEnd b B).toRingHom.comp Y.actionObj.action.toRingHom)
      (rationalDualBaseChangeHom P.preservation P.stability P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.universality P.compatibility b B W.hasDual W.geometry
        W.inverseBundle W.evaluation W'.hasDual W'.geometry W'.inverseBundle W'.evaluation
        (homToHom0 Y.polarization)) at h
    rw [rationalDualBaseChangeHom_homToHom0] at h
    exact h

variable (s : S ⟶ T) (q : Q ⟶ S) {r : Q ⟶ T} (hr : q ≫ s = r)

/-- The comparison from the reduction of the constant scheme to the direct
pullback of the residue scheme. -/
def constantReductionIso (B : AbelianScheme T) :
    (baseChange q).obj ((baseChange s).obj B) ≅ (baseChange r).obj B :=
  ((eqToIso (congrArg baseChange hr.symm) ≪≫ baseChangeCompNatIso s q).app B).symm

theorem constantReductionIso_comp {B C : AbelianScheme T} (f : Hom0 B C) :
    comp0 _ _ _ (rationalBaseChangeHom q (rationalBaseChangeHom s f))
        (homToHom0 (constantReductionIso s q hr C).hom) =
      comp0 _ _ _ (homToHom0 (constantReductionIso s q hr B).hom) (rationalBaseChangeHom r f) := by
  subst r
  change comp0 _ _ _ (rationalBaseChangeHom q (rationalBaseChangeHom s f))
      (homToHom0 (baseChangeCompIso s q C).inv) =
    comp0 _ _ _ (homToHom0 (baseChangeCompIso s q B).inv) (rationalBaseChangeHom (q ≫ s) f)
  exact (rationalBaseChangeCompNatIso s q).inv.naturality
    (X := Rationalization.of B) (Y := Rationalization.of C) f

end Langlands.Shimura.PEL.PolarizedWeilLevel
