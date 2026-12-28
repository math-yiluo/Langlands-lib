import Langlands.Endoscopy.CoTempered.SortedRefinement
import Langlands.Endoscopy.CoTempered.StarDiagram
import Langlands.Representation.Filtration.ObjectTransport
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Smooth.Factorization.TwoFactorExternalTensorProof
import Langlands.Representation.Tensor.FiniteProperties

/-! # The inducing member and the opposite Jacquet filtration of the sorted model -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification MainDiagram Induction.BinaryTensor
open Aubert.General GenericIntertwining _root_.CategoryTheory
universe u g r i o l
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

section
variable {H : Type g} [Group H] {A D T : Rep.{r} ℂ H}

/-- Transport both the support filtration and its refinements, keeping
exactly the same separating elements and complex eigenvalues. -/
theorem SeparatedJacquetPieces.transport (h : SeparatedJacquetPieces A T)
    (e : A.ρ.Equiv D.ρ) : SeparatedJacquetPieces D T := by
  obtain ⟨n, s, a, ha, hs⟩ := h
  refine ⟨n, LengthTwo.transport e s, a, ?_, ?_⟩
  · let φ := s.equivTransportGradedEquiv e a
    rcases ha with hb | ⟨U,hU,hne,⟨b⟩⟩
    · exact .inl ⟨φ.symm.trans hb.some⟩
    · exact .inr ⟨U,hU,hne,⟨φ.symm.trans b⟩⟩
  · intro b hb
    obtain ⟨k,t,ht,sep⟩ := hs b hb
    let φ := s.equivTransportGradedEquiv e b
    refine ⟨k, LengthTwo.transport φ t, fun j =>
      LengthTwo.isIrreducible_of_equiv (t.equivTransportGradedEquiv φ j) (ht j), ?_⟩
    intro j
    obtain ⟨z,x,y,hxy,hx,hy⟩ := sep j
    let f := t.equivTransportGradedEquiv φ j
    refine ⟨z,x,y,hxy,?_,hy⟩
    intro v
    obtain ⟨v,rfl⟩ := f.toLinearEquiv.surjective v
    have he : f.toLinearEquiv ((t.gradedRepresentation j).ρ z v) =
        ((LengthTwo.transport φ t).gradedRepresentation j).ρ z (f.toLinearEquiv v) :=
      LinearMap.congr_fun (f.isIntertwining' z) v
    exact he.symm.trans ((congrArg f.toLinearEquiv (hx v)).trans (map_smul f.toLinearEquiv x v))

end

section
variable {X : StarData.{u,g,r,i,o}} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
  {ρ : Λ} (H : HNTRealization X S ρ)

theorem HNTRealization.ordered_admissible : IsAdmissible H.orderedGL :=
  FiniteTensor.isAdmissible_external _ (fun j => (S.delta (H.induced.seg j)).property)

theorem HNTRealization.ordered_irreducible : H.orderedGL.IsIrreducible := by
  let R := fun j => ((S.linear (S.size (H.induced.seg j))).model
    (S.delta (H.induced.seg j))).representation
  have hi : ∀ j, (R j).IsIrreducible := fun j =>
    (S.delta (H.induced.seg j)).val.exists_eq.choose_spec.choose
  exact FiniteTensor.isIrreducible_external R fun j φ =>
    (admissibleSchur_scalarEndomorphism (R j) (S.delta (H.induced.seg j)).property (hi j) φ).exists

/-- The inducing member includes the marked residual representation. -/
theorem HNTRealization.product_irreducible :
    (external H.orderedGL X.τ.representation).IsIrreducible := by
  have hi := H.ordered_irreducible
  have ht : X.τ.representation.IsIrreducible :=
    (X.residual.packet.label X.residual.occ).val.exists_eq.choose_spec.choose
  exact TwoFactorExternalTensor.irreducible H.orderedGL X.τ.representation fun f =>
    (admissibleSchur_scalarEndomorphism H.orderedGL H.ordered_admissible hi f).exists

end

namespace MainDiagram.SortedModel.Refined
variable {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G]
  {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {ρ : Λ} {H : HNTRealization X S ρ}
  {middle : StarMiddle H} {Q : Parabolic X.G} (C : middle.model.Refined Q)

theorem inducing_irreducible : C.T.IsIrreducible :=
  LengthTwo.isIrreducible_of_equiv C.small.symm
    ((isIrreducible_comp_continuousMulEquiv_iff _ C.e).mpr H.product_irreducible)

variable {P' B : Subgroup X.G} (op : IsSemidirectDecomposition P' Q.M B)
  (hB : IsClosed (B : Set X.G))

/-- Opposite Jacquet coordinates on the upper induction. The domain is the
Jacquet module of the induction by stages, before using the outside charts. -/
def upperJacquet :
    ((jacquetFunctor.{g,max g r} op hB).obj (C.I.obj (C.S.inside C.π))).representation.Equiv
      ((jacquetFunctor.{g,max g r} op hB).obj
        (SmoothRep.of middle.model.P₂.act (Induction.smoothInduced_smooth _ _))).representation :=
  SmoothRep.equivOfIso ((jacquetFunctor.{g,max g r} op hB).mapIso (SmoothRep.mkIso
    (A := C.I.obj (C.S.inside C.π))
    (B := SmoothRep.of middle.model.P₂.act (Induction.smoothInduced_smooth _ _)) C.full))

/-- A single support calculation before changing the induction model works
for every factorization of the sorted operator and every lower action. -/
theorem jacquet_of_separation (hP : X.std.P = Q.P)
    (adj : Nonempty (C.I ⊣ jacquetFunctor.{g,max g r} op hB))
    (sep : SeparatedJacquetPieces
      ((jacquetFunctor.{g,max g r} op hB).obj (C.I.obj (C.S.inside C.π))).obj C.T.obj)
    (D : middle.model.Decomposition) (F : Column middle.model.P₂ X.I)
    (paired : X.I.act.IntertwiningMap X.I.act) :
    (D.maps F paired).JacquetData Q B :=
  ⟨hP, P', op, hB, C.T, C.inducing_irreducible, ⟨C.standard⟩, adj,
    sep.transport (C.upperJacquet op hB)⟩

end MainDiagram.SortedModel.Refined
end Langlands.Endoscopy.CoTempered
