import Langlands.Stabilization.Geometric.Descent.TransferDualLift
import Langlands.Stabilization.Geometric.Descent.TransferTorusAdjunction

/-! # The inverse pairing in the transfer phase -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open Langlands.Galois Langlands.ProfiniteCohomology Langlands.GroupScheme
open Langlands.Endoscopy Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Geometric.Descent.Transfer

open Elliptic Elliptic.KerOneFiniteLevel Elliptic.TorusShaGaloisNatural
open Singular Parameter GroupScheme.NumberFieldHasseKernel

variable {F : Type} [Field F] [NumberField F]
    {I G J : GroupScheme (Spec (CommRingCat.of F))}
    {hI : IsConnectedReductive I}

/-- Use the same family in all relative pairings over the given number field. -/
def arithmetic (h : TransferTorusAdjunctionStatement) (F : Type) [Field F] [NumberField F] :
    HasseFamily F := (h F).choose.hasse (h F).choose_spec

/-- Presentation of a Hasse class and a dual cocycle on the same torus
of a covering group. The conditions concern the two lifts separately. -/
structure PhasePresentation (x : NumberFieldHasseKernel F I) (a : localKernel (dualCentreRep hI)) where
  C : HasseCover I
  R : CommGroupScheme (Spec (CommRingCat.of F))
  T : CommGroupScheme (Spec (CommRingCat.of F))
  i : R ⟶ T
  p : T ⟶ C.D
  S : TorusSequence i p
  l : T.toGrp ⟶ C.z.H
  over_q : l ≫ C.q = CommGroupScheme.groupHom p
  L : TorusLift i p
  class_eq : h1Map (pointMap l _) (pointMap_smul l) (Quotient.mk _ L.mu) =
    galoisClass C.z.H (C.lift x)
  κ : fixedDual (geometricAction F R)
  s : dualCentreRep S.mid
  restriction : S.restrict s = κ.val
  discrepancy : ∀ σ, (dualCentreMap S.mid hI (l ≫ C.z.p)).hom (val _ a.val σ) =
    s - (dualCentreRep S.mid).ρ σ s

namespace PhasePresentation

variable {x : NumberFieldHasseKernel F I} {a : localKernel (dualCentreRep hI)}
  (P : PhasePresentation x a)

omit [NumberField F] in
private theorem affine (T : CommGroupScheme (Spec (CommRingCat.of F))) (h : IsTorus T.toGrp) :
    IsAffine T.toGrp.X.left := by
  have := h.isConnectedReductive_of_fieldSplitting.isAffineHom
  exact isAffine_of_isAffineHom T.toGrp.X.hom

theorem projected : haveI := affine P.C.D P.C.torus
    P.L.projected = galoisClass P.C.D.toGrp (P.C.project x) := by
  have := affine P.C.D P.C.torus
  rw [HasseCover.project, galoisClass_map, ← P.class_eq, TorusLift.projected,
    h1Map_mk, h1Map_mk, h1Map_mk]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  dsimp only
  rw [← P.over_q]
  simp only [pointMap, affinePointsTarget_apply, Category.assoc]
  rfl

/-- The arithmetic Tate value of the corrected adelic cocycle. -/
def value : ℂˣ :=
  have := affine P.T P.S.middleTorus
  have := P.S.middleTorus.smooth
  tate P.S.kernelTorus P.L.ν (component _ P.κ)

/-- The inverse pairing of (5.5), for a compatible torus presentation. -/
theorem inverse_pairing (A : HasseFamily F) :
    (P.value : ℂ) = (A.pairing hI x ⟨cohomologyπ _ 1 a.val, a.property⟩)⁻¹ := by
  have := affine P.T P.S.middleTorus
  have := P.S.middleTorus.smooth
  have := affine P.C.D P.C.torus
  have hd : P.C.DualLift P.S P.κ a.val :=
    ⟨P.l, P.s, P.over_q, P.restriction, P.discrepancy⟩
  have e := P.S.inverse_pairing P.L (A.adjoint P.S) P.projected (P.C.dual_boundary P.S hd)
  rw [P.C.pairing] at e
  exact e

end PhasePresentation

variable {i : I ⟶ G} {y : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
  (hi : (G.pointCentralizer y).IsRepresentedBy i)
  [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [Smooth I.X.hom] [GeometricallyConnected I.X.hom]
  {D : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The inverse of the corrected torus value is the character of the
rational class that occurs in the averaging calculation. -/
theorem phase_eq (A : HasseFamily F) (hG : IsConnectedReductive G)
    (j : J ⟶ G) (hj : IsDerivedSubgroup j) (hJ : IsSimplyConnected J)
    (q : G ⟶ D.toGrp) (hD : IsTorus D.toGrp)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) q)
    {a : localKernel (dualCentreRep hI)} {c : AdelicallyConjugateClasses (F := F) y}
    (P : PhasePresentation (adelicallyConjugateClassesEquivRelativeHasseKernel hi c).val a) :
    (A.data hI hG i j hj hJ q hD hq).phase hi a c = (P.value : ℂ)⁻¹ := by
  rw [P.inverse_pairing A, inv_inv]
  rfl

end Langlands.Stabilization.Geometric.Descent.Transfer
