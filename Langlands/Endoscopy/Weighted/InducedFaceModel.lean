import Langlands.Endoscopy.Weighted.InducedFaceEmbedding
import Langlands.Endoscopy.Weighted.LocalFaceModelExistence

/-! # Integral face comparison for the induced rows -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard CentralProjection
open scoped ValuativeRel

universe u x y a b c v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {E : RootInduction ρ σ S M}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {R : Node S}
  {p : ℕ} [Fact p.Prime] [CharP F p]

namespace InducedDatum
variable (B : InducedDatum ρ R) {k : InvariantCut B.η B.T} (A : k.Interval)
    (B' : InducedDatum ρ (B.nodeAt A))

omit [Finite Γ] in
/-- Identify the new ambient roots with the selected roots using the
indices in the original datum. -/
theorem exists_face_index {Z : Set B.H.I} (hz : Z = A.roots) :
    ∃ r : B'.H.I ≃ ↥Z, ∀ j, (B.index (r j)).val = (B'.index j).val := by
  let f : ↥Z → ↥(B.nodeAt A).val :=
    fun i => ⟨(B.index i).val, i.val, hz ▸ i.property, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have hv := congrArg Subtype.val hij
      exact Subtype.ext (B.index.injective (Subtype.ext hv))
    · rintro ⟨_, i, hi, rfl⟩
      exact ⟨⟨i, hz.symm ▸ hi⟩, rfl⟩
  let g := Equiv.ofBijective f hf
  exact ⟨B'.index.trans g.symm, fun j => congrArg Subtype.val (g.apply_symm_apply (B'.index j))⟩

end InducedDatum

namespace InducedBlocks
variable {B : InducedBlocks.{u,x,y} ρ R e} {b : RegularParameter π ρ S}
namespace ClassModel
variable (K : B.ClassModel b) (A : B.directions.cut.Interval)
  {B' : InducedBlocks.{u,x,y} ρ (B.datum.nodeAt A) e} (K' : B'.ClassModel b)

/-- Construct a face embedding for independently chosen models. -/
def embeddingOfModel (h : LocalFaceModelStatement.{u,v,a,b,c} π p) :
    K.Embedding A K' := by
  let ν := (K.C.exists_face_direction A).choose
  have hz : (K.C.direction ν).zeros = A.roots := (K.C.exists_face_direction A).choose_spec
  let d := B'.datum.restrict.e.trans B.datum.restrict.e.symm
  have hd (x : B'.datum.H.X) : B.datum.restrict.e (d x) = B'.datum.restrict.e x :=
    B.datum.restrict.e.apply_symm_apply _
  let r := (B.datum.exists_face_index A B'.datum hz).choose
  have hi (j) : (B.datum.index (r j)).val = (B'.datum.index j).val :=
    (B.datum.exists_face_index A B'.datum hz).choose_spec j
  have hr (j) : d (B'.datum.H.datum.root j) = B.datum.H.datum.root (r j) := by
    apply B.datum.restrict.e.injective
    rw [hd, B'.datum.root, B.datum.root, hi]
  have hm := h K.C K'.C K.pinning K'.pinning ν d r hr
    (fun j x => by rw [B'.datum.pairing, B.datum.pairing, hd, hi])
    (fun g x => by
      apply B.datum.restrict.e.injective
      rw [hd, B'.datum.action, B.datum.action, hd])
  have hs := A.contains.trans hz.ge
  have hb : ∀ j, ∃ i, d (B'.datum.H.datum.root j) = B.datum.H.datum.root i ∧
      (j ∈ B'.datum.T ↔ i ∈ B.datum.T) :=
    fun j => ⟨r j, hr j, by rw [B'.datum.roots, B.datum.roots, hi]⟩
  let P := Classical.choice hm
  exact ⟨ν, P.embedding K.pinning hs hb, P.torus K.pinning hs hb⟩

end ClassModel
end InducedBlocks

theorem InducedBlockFamily.matched_of_model {h : InvariantCut σ M}
    (I : InducedBlockFamily.{u,x,y} h E e) (he : InvariantFrame σ e)
    {b : RegularParameter π ρ S} (K : ∀ L R hr, (I.row L R hr).KeptModel b)
    (hf : LocalFaceModelStatement.{u,v,a,b,c} π p) : I.Matched K he := by
  intro L R hr B A _
  exact InducedBlocks.KeptModel.matches_of_embedding _ _ _
    (InducedBlocks.ClassModel.embeddingOfModel _ _ _ hf)

namespace RootInduction.LocalData.PeelBlocks
variable {A : InducedDiagram E} {L : E.LocalData A π e} {hd : LeviDirections σ M}
  {hc : E.HasChamber} {he : InvariantFrame σ e} (T : PeelBlocks.{u,x,y} L hd hc he)
  (b : RegularParameter π ρ S) (hi : ∀ i, (L.Ui i).Standard)
  (hl : ∀ N hN R hr, (T.lower N hN R hr).U.Standard)

include hi hl in
/-- Retained compatibility follows from integral face realization. -/
theorem equation_of_face_model {Place : Type*} (P : PlacePartition Place)
    (hf : LocalFaceModelStatement.{u,v,a,b,c} π p)
    (hm : (T.family b).RemovedCompatible he)
    (hw : ∀ N, T.original b P P.whole N = T.expansion b P P.whole N)
    (hr : ∀ N, T.original b P P.remove N = T.expansion b P P.remove N)
    (hn : T.remove.value ⊥ ≠ 0) : L.Equation b :=
  T.equation_of_matched b hi hl P ((T.family b).matched_of_model he _ hf) hm hw hr hn

end RootInduction.LocalData.PeelBlocks
end Langlands.Endoscopy.Weighted
