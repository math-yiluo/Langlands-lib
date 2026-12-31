import Langlands.Endoscopy.TwistedAubert.WholeRowTensor
import Langlands.Endoscopy.TwistedAubert.RowProducts
import Langlands.Representation.Classification.LeftCuspidalDerivative.PieceTools
import Langlands.Representation.Tensor.SmoothSubquotients

/-! # Reading a single row of a whole geometric grade -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear PadicField.TopologicalData Aubert Aubert.SegmentPolynomialSurjectivity
open Langlands.Classification.LeftCuspidalDerivative
universe u v w

namespace RowRestriction

variable {ι : Type*} [DecidableEq ι] {H : ι → Type u} [∀ i, Group (H i)]
  {G : Type u} [Group G] {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {X : Type v} [AddCommGroup X] [Module ℂ X]

private theorem cancel_comp {H : Type u} [Group H] (ρ : Representation ℂ G X) (e : H ≃* G) :
    (ρ.comp e.toMonoidHom).comp e.symm.toMonoidHom = ρ := by
  ext g v
  change ρ (e (e.symm g)) v = ρ g v
  rw [e.apply_symm_apply]

/-- On restriction to a single factor, precomposed with a group equivalence, an
irreducible subquotient already occurs in that pulled-back factor. -/
theorem factor (J : ∀ i, Representation ℂ (H i) (V i)) (k : ι) (e : G ≃* H k)
    (ρ : Representation ℂ G X) (hρ : ρ.IsIrreducible)
    (h : WeylBranchPieces.IsSubquotient
      (((FiniteTensor.external J).comp (MonoidHom.mulSingle H k)).comp e.toMonoidHom) ρ) :
    WeylBranchPieces.IsSubquotient ((J k).comp e.toMonoidHom) ρ := by
  have h' := h.comp e.symm.toMonoidHom
  rw [cancel_comp] at h'
  let := hρ
  have hi := CuspidalSupport.isIrreducible_comp_of_surjective ρ e.symm.toMonoidHom
    e.symm.surjective
  have hn := (isSubquotient_factor_of_external_comp_mulSingle J k _ hi h').comp e.toMonoidHom
  have he : (ρ.comp e.symm.toMonoidHom).comp e.toMonoidHom = ρ := cancel_comp ρ e.symm
  rw [he] at hn
  exact hn

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{u} p) {n a b : ℕ}
local instance topology : TopologicalSpace E.Carrier := E.canonicalTopologicalData.topology

/-- Transport on the testing group of a row. -/
def changeRank (h : a = b) : GeneralLinear a E.Carrier ≃ₜ* GeneralLinear b E.Carrier := by
  subst b
  exact ContinuousMulEquiv.refl _

abbrev slot (C : BlockShape n) (k : Fin C.length) :
    GeneralLinear (C.size k) E.Carrier →* C.Levi E.Carrier :=
  MonoidHom.mulSingle (fun j => GeneralLinear (C.size j) E.Carrier) k

theorem slot_continuous (C : BlockShape n) (k : Fin C.length) : Continuous (slot E C k) :=
  continuous_mulSingle (A := fun j : Fin C.length => GeneralLinear (C.size j) E.Carrier) k

end RowRestriction

namespace GLComplex.Columns
open RowRestriction
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {n a b m : ℕ} {C : BlockShape n}
local notation "D" => E.canonicalTopologicalData
local instance restrictionTopology : TopologicalSpace E.Carrier := (D).topology
local instance restrictionTopRing : IsTopologicalRing E.Carrier :=
  NormalizedIntertwining.isTopologicalRing (D)
variable {Y : GLComplex.{u,v} E.canonicalTopologicalData n}
section Word
variable {L : Y.Columns} {f : Fin m → Fin L.k}
    {U : SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)}

theorem IsWord.change_rank (h : L.IsWord U f) (he : a = b) :
    L.IsWord (SmoothRep.pullback (changeRank E he) U) f := by
  subst a
  exact h

set_option maxHeartbeats 1000000 in
theorem IsWord.support_eq (h : L.IsWord U f)
    {X : SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)}
    (hi : X.IsIrreducible) (hx : SmoothRep.IsSubquotient X U) :
    SupportGrading.classSupport E D b (GeneralLinear.irreducibleIsoClass b E.Carrier X hi) =
      ∑ k, ({L.ρ (f k)} : Multiset (D).CuspidalDatum.{max u v,u}) := by
  obtain ⟨s,⟨e⟩⟩ := h
  let d := SegmentProductDatum.ofCuspidals D (L.ρ ∘ f) s (fun k => L.A (f k))
  have hd : d.HasSegmentSocles := SegmentProductDatum.ofCuspidals_hasSegmentSocles D
    (L.ρ ∘ f) s (fun k => L.A (f k)) (fun k => L.represents (f k))
  rw [classSupport_of_isSubquotient.{u,v} E D d hd X hi (hx.of_iso_right (SmoothRep.mkIso e)),
    Multisegment.cuspidalContent,SegmentProductDatum.multisegment,Multiset.map_coe,
    List.map_ofFn,Multiset.sum_coe,List.sum_ofFn]
  exact Finset.sum_congr rfl (fun k _ => (d.segments k).cuspidalContent_of_length_one rfl)

end Word

variable (L : Y.Columns) (R : RowRefinement L.shape C) {Z : Rep.{max u v} ℂ (C.Levi E.Carrier)}
    (e : Z.ρ.Equiv (FiniteTensor.external fun k => (L.groupedBlocks R k).representation))

include e in
theorem smooth_of_rows : IsSmooth Z.ρ :=
  isSmooth_of_injective e.toIntertwiningMap e.injective
    (FiniteTensor.externalSmoothObject (L.groupedBlocks R)).isSmooth

set_option maxHeartbeats 1000000 in
include e in
theorem restricted_row (k : Fin C.length)
    (θ : GeneralLinear a E.Carrier ≃ₜ* GeneralLinear (C.size k) E.Carrier)
    {X : SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier)} (hi : X.IsIrreducible)
    (hx : WeylBranchPieces.IsSubquotient (Z.ρ.comp ((slot E C k).comp θ.toMonoidHom))
      X.representation) : SmoothRep.IsSubquotient X (SmoothRep.pullback θ (L.groupedBlocks R k)) := by
  let g := (slot E C k).comp θ.toMonoidHom
  have h := WeylBranchPieces.IsSubquotient.of_equiv_left (CuspidalSupport.equivComp e.symm g) hx
  exact SmoothRep.isSubquotient_iff_representation.mpr
    (RowRestriction.factor (fun j => (L.groupedBlocks R j).representation) k θ.toMulEquiv
      X.representation hi h)

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
