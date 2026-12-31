import Langlands.Endoscopy.Classification.ProperInducingBlocks
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Unique coherent labels in given general linear coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Classification Langlands.Correspondence Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
universe u v w i f h o g r

namespace LocalGroup
variable {L : LocalGroup.{g}} {J : LocalGroup.{f}} (e : L.X ≃ₜ* J.X)

theorem irr_eq_of_equiv {d d' : L.Irr.{g,r}}
    (h : Nonempty ((L.model d).representation.Equiv (L.model d').representation)) : d = d' :=
  Subtype.ext (d.val.exists_eq.choose_spec.choose_spec.symm.trans
    (((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv d.val.exists_eq.choose_spec.choose
      d'.val.exists_eq.choose_spec.choose).mpr h).trans d'.val.exists_eq.choose_spec.choose_spec))

/-- Transport a representation class. No measures are compared in this operation. -/
def pullLabel (d : J.Irr.{f,r}) : L.Irr.{g,r} := by
  let A := SmoothRep.pullback e (J.model d)
  have hi : A.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff
    (J.model d).representation e).mpr d.val.exists_eq.choose_spec.choose
  let c := SmoothRep.irreducibleIsoClass A hi
  refine ⟨c,?_⟩
  obtain ⟨E⟩ := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv
    c.exists_eq.choose_spec.choose hi).mp c.exists_eq.choose_spec.choose_spec
  exact isAdmissible_of_equiv E.symm (isAdmissible_comp_continuousMulEquiv _ e d.property)

theorem model_pullLabel (d : J.Irr.{f,r}) :
    Nonempty ((L.model (pullLabel e d)).representation.Equiv
      ((J.model d).representation.comp e.toMonoidHom)) := by
  let c := (pullLabel e d).val
  have hi : (SmoothRep.pullback e (J.model d)).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ e).mpr d.val.exists_eq.choose_spec.choose
  exact (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv
    c.exists_eq.choose_spec.choose hi).mp c.exists_eq.choose_spec.choose_spec

end LocalGroup

namespace PacketTable.GeneralLinear
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p}
    {e : ReciprocityCandidate F} {c : SupercuspidalMap.{f,0,max f h} F}
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,f,max f h,o} K} {T : B.GeneralLinear}
    {R : ∀ b, WeilRow F (B.C.lDim b)}
local instance labelTopology (F : PadicField.{f} p) : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

theorem HeadAt.unique {L : ℕ → LocalGroup.{f}}
    {ι : ∀ n, (L n).X ≃* Langlands.GeneralLinear n F.Carrier} {n : ℕ}
    {d d' : LocalGroup.Irr.{f,max f h} (L n)}
    {A : F.canonicalTopologicalData.Multisegment.{max f h,f}}
    (hd : HeadAt.{f,h} (F := F) L ι d A) (hd' : HeadAt.{f,h} (F := F) L ι d' A) : d = d' := by
  obtain ⟨π,hπ,⟨E⟩⟩ := hd
  obtain ⟨σ,hσ,⟨P⟩⟩ := hd'
  obtain ⟨i⟩ := AssemblyUniqueness.nonempty_iso_of_isLanglandsHead.{f,h} hπ hσ
  exact LocalGroup.irr_eq_of_equiv ⟨(E.trans (CuspidalSupport.equivComp (SmoothRep.equivOfIso i)
    (ι n).toMonoidHom)).trans P.symm⟩

variable (B) (R) (L : ℕ → LocalGroup.{f})
    (ι : ∀ n, (L n).X ≃ₜ* Langlands.GeneralLinear n F.Carrier)
    (hc : SupercuspidalDeterminantCompatibility F e c)

/-- Pull the matrix heads back to the given point groups in all sizes. -/
def headLabels (b : B.C.Block) : LocalGroup.Irr.{f,max f h} (L (B.C.dim b)) :=
  LocalGroup.pullLabel (J := matrixGroup F (B.C.dim b)) (ι _) ((matrix_heads B R hc).choose b)

theorem headLabels_head : (show B.GeneralLinear from ⟨L,headLabels B R L ι hc⟩).HeadModels c R
    (fun n => (ι n).toMulEquiv) := by
  intro b
  obtain ⟨π,hπ,⟨P⟩⟩ := (matrix_heads B R hc).choose_spec.2 b
  obtain ⟨E⟩ := LocalGroup.model_pullLabel (L := L (B.C.dim b)) (J := matrixGroup F (B.C.dim b))
    (ι _) ((matrix_heads B R hc).choose b)
  exact ⟨π,hπ,⟨E.trans (CuspidalSupport.equivComp P (ι _).toMulEquiv.toMonoidHom)⟩⟩

theorem coherent_iff_labels (a : ∀ b, LocalGroup.Irr.{f,max f h} (L (B.C.dim b))) :
    (show B.GeneralLinear from ⟨L,a⟩).CoherentRows c R ι ↔ a = headLabels B R L ι hc := by
  rw [coherentRows_iff hc]
  constructor
  · intro ha
    exact funext fun b => (ha b).unique (headLabels_head B R L ι hc b)
  rintro rfl
  exact headLabels_head B R L ι hc

include hc in
theorem existsUnique_coherent : ∃! a : ∀ b, LocalGroup.Irr.{f,max f h} (L (B.C.dim b)),
    (show B.GeneralLinear from ⟨L,a⟩).CoherentRows c R ι := by
  exact ⟨headLabels B R L ι hc,(coherent_iff_labels B R L ι hc _).mpr rfl,
    fun a => (coherent_iff_labels B R L ι hc a).mp⟩

end PacketTable.GeneralLinear
end Langlands.Endoscopy.Classification
