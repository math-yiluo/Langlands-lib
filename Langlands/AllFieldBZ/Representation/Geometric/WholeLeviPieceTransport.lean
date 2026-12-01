import Langlands.AllFieldBZ.Representation.CuspidalSupport.AssociatedGeometricPiecesEquivalenceProof
import Langlands.AllFieldBZ.Representation.Geometric.GeometricLemmaStatement
import Langlands.Representation.Geometric.WholeLeviPieceTransport

/-! The geometric piece when the flattened source fills the target Levi. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.Geometric

open Langlands.GeneralLinear Langlands.Geometric CategoryTheory
open Langlands.CuspidalSupport (ConjugatesLevi transport isSmooth_transport subgroupEqualityEquiv)
open Langlands.AllFieldBZ.CuspidalSupport (fullRefinedInductionEquiv)
open Langlands.Classification.SegmentEdge (subgroupEqualityCompEquiv
  intersectionTransportEquivOf)

universe uF uV

variable {F : LocalFieldPackage.{uF}}
  (T : F.TopologicalData) {n : ℕ} (B C : BlockShape n)
  (w : Equiv.Perm (Fin n)) (S : BlockRefinement B) (R : BlockRefinement C)
  (hS : sourceLevi F.Carrier B C w = refinedLevi F.Carrier B S)
  (hR : sourceLevi F.Carrier C B w⁻¹ = refinedLevi F.Carrier C R)
  (hw : ConjugatesLevi (F := F.Carrier) (B.flatten S) C w)

set_option maxHeartbeats 1200000 in
/-- When the flattened source refinement is conjugated onto the whole target,
the geometric piece is its actual transported normalized refined Jacquet
module. -/
def wholeLeviGeometricPieceEquiv :
    letI := T.topology
    ∀ A : SmoothRep.{0, uF, uV} ℂ (B.Levi F.Carrier),
      ((Langlands.AllFieldBZ.Geometric.geometricPieceFunctor T B C w S R hS hR).obj A).ρ.Equiv
        (transport (B.flatten S) C w hw
          ((T.normalizedRefinedJacquet B S A.representation).comp
            (flattenedLeviEquiv F.Carrier B S).toMonoidHom)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A
  let J := (T.normalizedRefinedJacquetFunctor B S).obj A
  let e := flattenedLeviEquiv F.Carrier B S
  let ρ := J.representation.comp e.toMonoidHom
  have eJ0 : J.representation.Equiv (ρ.comp e.symm.toMonoidHom) :=
    (FiniteTensorFiltration.compSymmComp J.representation e).symm
  let J' := (subgroupEqualityFunctor _ _ hS.symm).obj J
  let ψ := e.symm.toMonoidHom.comp (MulEquiv.subgroupCongr hS.symm).symm.toMonoidHom
  have hψ : ∀ x, (B.flatten S).leviEmbedding F.Carrier (ψ x) =
      B.leviEmbedding F.Carrier x.val := by
    intro x
    exact flattenedLeviEquiv_symm_embedding F.Carrier B S
      ((MulEquiv.subgroupCongr hS.symm).symm x)
  have eJ' : J'.representation.Equiv (ρ.comp ψ) :=
    subgroupEqualityCompEquiv _ _ hS.symm J ρ e.symm.toMonoidHom eJ0
  let τ := transport (B.flatten S) C w hw ρ
  let Q := (intersectionTransportFunctor F.Carrier B C w).obj J'
  have eQ : Q.representation.Equiv
      (τ.comp (sourceLevi F.Carrier C B w⁻¹).subtype) :=
    intersectionTransportEquivOf B C (B.flatten S) w hw ψ hψ J'.representation ρ eJ'
  let Q' := (subgroupEqualityFunctor _ _ hR).obj Q
  have eQ' : Q'.representation.Equiv (τ.comp (refinedLevi F.Carrier C R).subtype) :=
    subgroupEqualityEquiv _ _ hR Q τ eQ
  have hfullR : refinedLevi F.Carrier C R = ⊤ :=
    hR.symm.trans (targetLevi_eq_top_of_flattened_conjugates B C S w hw)
  have hρ : IsSmooth ρ := isSmooth_comp e.toMonoidHom
    (flattenedLeviEquivContinuous F.Carrier B S).continuous J.isSmooth
  have hτ : IsSmooth τ := isSmooth_transport (B.flatten S) C w hw hρ
  exact (fullRefinedInductionEquiv T C R hfullR Q'.representation τ eQ' hτ : _)

end Langlands.AllFieldBZ.Geometric
