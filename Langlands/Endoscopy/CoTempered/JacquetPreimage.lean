import Langlands.Endoscopy.CoTempered.JacquetTarget
import Langlands.Endoscopy.CoTempered.JacquetHead
import Langlands.Endoscopy.CoTempered.SwapPresentation
import Langlands.Endoscopy.Classification.LocalArthurPlaneProof
import Langlands.Endoscopy.Classification.LocalAubertSign
import Langlands.Endoscopy.Classification.SwapDerivative

/-! # The assigned Aubert preimage of the tempered derivative -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet
open scoped Classical
universe g r i o w t v k h
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {y : Key K} {p : B.Presentation y}
    {W : Type w} {L : TableLabels B W} {τ : TableOcc B} {n : ℕ}
    {I : InfinitesimalData.{t,v,k,h} B.C}

/-- The smaller presentation has residual parameter obtained by exchanging
the two special linear factors of the actual tempered derivative. -/
structure JacquetPreimage (p : B.Presentation y) (τ : TableOcc B) where
  φ : p.residual.G.Param
  key : (⟨p.residual.G,p.residual.field_eq,φ⟩ : Key K) = τ.key
  swapped : swapClass φ.val = p.residual.ψ.val

namespace JacquetPreimage
variable (P : JacquetPreimage p τ)

private def recover {x : Key K} (ψ : τ.key.G.Param) (swapped : swapClass τ.key.ψ.val = ψ.val)
    (eq : x = ⟨τ.key.G,τ.key.field_eq,ψ⟩) :
    {φ : x.G.Param // (⟨x.G,x.field_eq,φ⟩ : Key K) = τ.key ∧ swapClass φ.val = x.ψ.val} := by
  subst x
  exact ⟨τ.key.ψ,rfl,swapped⟩

/-- Use the residual equality of a reconstructed presentation. -/
def ofResidual (ψ : τ.key.G.Param) (swapped : swapClass τ.key.ψ.val = ψ.val)
    (eq : p.residual = ⟨τ.key.G,τ.key.field_eq,ψ⟩) : JacquetPreimage p τ :=
  let a := recover (τ := τ) ψ swapped eq
  ⟨a.val,a.property.1,a.property.2⟩

private theorem temp {x : Key K} (h : x = τ.key) : x.G.Tempered x.ψ := h.symm ▸ τ.tempered

include P in
theorem co : p.residual.G.CoTempered p.residual.ψ := ⟨P.φ,temp P.key,P.swapped⟩

include P in
theorem bound (h : τ.key.G.degree ≤ n) : p.residual.G.degree ≤ n := by
  rw [← P.key] at h
  exact h

include P in
/-- The tempered key in every such row is the derivative key. -/
theorem original (d : B.Swap p.residual) : d.original = τ.key := by
  have he : d.φ.val = P.φ.val := by
    rw [← swapClass_swapClass d.φ.val,d.swapped,← P.swapped,swapClass_swapClass]
  exact (congrArg (fun a : p.residual.G.Param => Key.mk p.residual.G p.residual.field_eq a)
    (Subtype.ext he)).trans P.key

/-- Coordinates on the assigned row, allowing repeated block classes. -/
structure Coordinates {x : Key K} (X : B.AubertRow I x) (L : TableLabels B W)
    (basis : W ↪ I.Class) where
  blocks : X.swap.Blocks
  bases : X.Bases
  read : ∀ j, basis (L.label X.swap.original (blocks.index j)).1 = bases.base j
  length : ∀ j, (L.label X.swap.original (blocks.index j)).2 = B.C.arthurDim ((B.P x).block j)
  trace : ∀ j w d, Matrix.trace ((B.block x.G x.field_eq
    ((B.P X.swap.original).block (blocks.index j))).val ((w,d),1)).val =
    Matrix.trace ((B.block x.G x.field_eq ((B.P x).block j)).val ((w,1),d)).val

/-- Obtain the coordinates from the permutation of block classes and
compatibility of the component map on each class. -/
theorem Coordinates.ofLabels (labels : SwapLabelsStatement.{t,v,k,i,g,r,o})
    {x : Key K} (X : B.AubertRow I x) (L : TableLabels B W) (basis : W ↪ I.Class)
    (s : Equiv.Perm B.C.Block) (ex : ExchangesAt B x s) (comp : SwapComponent s X.swap)
    (pres : ∀ z, B.Presents z)
    (lin : LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val))
    (bases : X.Bases)
    (read : ∀ j k, (B.P X.swap.original).block k = s ((B.P x).block j) →
      basis (L.label X.swap.original k).1 = bases.base j ∧
      (L.label X.swap.original k).2 = B.C.arthurDim ((B.P x).block j)) :
    Nonempty (Coordinates X L basis) := by
  obtain ⟨_,_,_,e,he,iso,dim⟩ := labels x X.swap.φ s X.swap.swapped (pres x)
    (pres X.swap.original) ex lin
  refine ⟨⟨⟨e,iso,dim,fun j => comp _ _ (he j)⟩,bases,fun j => (read _ _ (he j)).1,
    fun j => (read _ _ (he j)).2,?_⟩⟩
  intro j w d
  change Matrix.trace ((B.block x.G x.field_eq ((B.P X.swap.original).block (e j))).val
    ((w,d),1)).val = _
  rw [he]
  exact ex.trace _ _ _ _

private def member {x : Key K} (h : x = τ.key) : (B.packet x).Occ := h.symm ▸ τ.occ

private theorem occurrence {x : Key K} (h : x = τ.key) (ht : x.G.Tempered x.ψ)
    (hg : (B.P x).bad = 0) : (⟨x,ht,hg,member h⟩ : TableOcc B) = τ := by
  subst x
  rfl

variable (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,h} B n) (h : τ.key.G.degree ≤ n)

/-- The row at the smaller residual key, in the same degree bound. -/
abbrev row (P : JacquetPreimage p τ) (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,h} B n)
    (h : τ.key.G.degree ≤ n) := U.source p.residual (P.bound h) P.co

variable (assigned : U.Assigned) {basis : W ↪ U.R.Class}
    (E : Coordinates (P.row U h) L basis)

/-- The target uses the family's assigned member over the actual tempered
occurrence, transported only along the equality of tempered keys. -/
def target (P : JacquetPreimage p τ) (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,h} B n)
    (h : τ.key.G.degree ≤ n) (assigned : U.Assigned) {basis : W ↪ U.R.Class}
    (E : Coordinates (P.row U h) L basis) : JacquetTarget.{g,r,i,o,w,t,v,k,h} p L where
  I := U.R
  row := P.row U h
  dual := U.J
  assigned := assigned _ _ _
  good := by rw [P.original]; exact τ.good
  c := member (P.original _)
  index := E.blocks.index
  length := E.length
  generator := E.blocks.gen
  basis := basis
  fixed := by intro j; rw [E.read]; exact E.bases.fixed j
  middle := by intro j hj; rw [E.read]; exact E.bases.middle j hj

theorem target_occ : (P.target U h assigned E).occ = τ :=
  occurrence (P.original _) _ _

theorem target_trace (j : (B.P p.residual).I) (w d) :
    Matrix.trace ((B.block p.residual.G p.residual.field_eq
      ((B.P (P.target U h assigned E).row.swap.original).block ((P.target U h assigned E).index j))).val
      ((w,d),1)).val =
    Matrix.trace ((B.block p.residual.G p.residual.field_eq ((B.P p.residual).block j)).val
      ((w,1),d)).val := E.trace j w d

theorem target_inducing {A : Equiv.Perm (TableIrr B)} (act : JacquetHead.Action U.J A) :
    A.symm τ.code = ⟨(B.P p.residual).group,
      (B.packet p.residual).label (P.target U h assigned E).inducing⟩ := by
  let Z := P.target U h assigned E
  have he := JacquetHead.preimage act Z.assigned Z.inducing
  have code : Z.occ.code = (⟨(B.P Z.row.swap.original).group,
      (B.packet Z.row.swap.original).label (Z.assigned.choose.symm Z.inducing)⟩ : TableIrr B) :=
    congrArg (fun i => (⟨(B.P Z.row.swap.original).group,
      (B.packet Z.row.swap.original).label i⟩ : TableIrr B))
        (Z.assigned.choose.symm_apply_apply Z.c).symm
  exact (congrArg A.symm ((congrArg TableOcc.code (P.target_occ U h assigned E).symm).trans code)).trans he

end JacquetPreimage
end Langlands.Endoscopy.CoTempered
