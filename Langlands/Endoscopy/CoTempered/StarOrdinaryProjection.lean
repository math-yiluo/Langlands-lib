import Langlands.Endoscopy.CoTempered.StarFamilyPositions

/-! # The ordinary face of a single linear block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open HaarModulus MixedProductTensor StarPairColumn StarLinearSegment StarFamilyPositions
open PadicField.TopologicalData
universe t v k i g r o u

namespace StarOrdinaryProjection

/-- Read the two diagonal matrices on a subgroup of the block Levi. -/
def blocks {E : Type u} [Field E] {m l n : ℕ} (hm : 0 < m) (hl : 0 < l) (h : m+l = n)
    {D : Subgroup (GeneralLinear n E)}
    (hd : D ≤ (BlockShape.ofPair m l hm hl h).leviSubgroup E) :
    D →* GeneralLinear m E × GeneralLinear l E where
  toFun z := (((BlockShape.ofPair m l hm hl h).leviEquiv E).symm (Subgroup.inclusion hd z) (0 : Fin 2),
    ((BlockShape.ofPair m l hm hl h).leviEquiv E).symm (Subgroup.inclusion hd z) (1 : Fin 2))
  map_one' := by simp; rfl
  map_mul' x y := by simp; rfl

/-- Coordinates at the ordinary face. The first block has size `m`, the
remaining block has size `l`. The map `q` reads the large GL coordinate. -/
def Face {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {H H' : B.C.G}
    {E : Type u} [Field E] [TopologicalSpace E] {m n : ℕ}
    [LocallyCompactSpace (GeneralLinear n E)] [NonarchimedeanGroup (GeneralLinear n E)]
    (L : TableLevi B E H H' m) (l : ℕ)
    {M N : Type g} [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
    (A : ParabolicModel (B.Y.group H).X (M × N)) (q : A.P → GeneralLinear n E) : Prop :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  let κ := closedInverseHalfCharacter L.U L.closed L.M L.decomp.levi_le_normalizer
  let j := fun z : GeneralLinear m E => L.equiv.symm (z,1)
  ∃ (hm : 0 < m) (hl : 0 < l) (h : m+l = n),
    let C := BlockShape.ofPair m l hm hl h
    let U := C.unipotentSubgroup E
    ∃ (hu : L.U ≤ A.P) (hj : ∀ z, (j z).val ∈ A.P)
      (D : Subgroup (GeneralLinear n E)) (hd : D ≤ C.leviSubgroup E)
      (hc : IsClosed (U : Set (GeneralLinear n E)))
      (hn : D ≤ Subgroup.normalizer (U : Set (GeneralLinear n E)))
      (a : GeneralLinear m E → D),
      (∀ z, blocks hm hl h hd (a z) = (z,1)) ∧
      (∀ w : L.U, (A.project ⟨w,hu w.property⟩).2 = 1) ∧
      (∀ z, (A.project ⟨j z,hj z⟩).2 = 1) ∧
      (∀ w : L.U, A.half.toMonoidHom ⟨w,hu w.property⟩ = 1) ∧
      (∀ z, κ (j z) * A.half.toMonoidHom ⟨j z,hj z⟩ = closedInverseHalfCharacter U hc D hn (a z)) ∧
      (∀ w : L.U, q ⟨w,hu w.property⟩ ∈ U) ∧
      (∀ z, q ⟨j z,hj z⟩ = (a z).val)

end StarOrdinaryProjection

/-- The matrix conditions give the tensor comparison for every action `ρ`
on the extracted block. -/
def StarOrdinaryProjectionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max u r,o} K} {H H' : B.C.G}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData),
    letI := T.topology
    ∀ {m n : ℕ} (Δ : Segment.{r,u} T), Δ.rank = m → 1 < Δ.length → n = Δ.degree →
    letI := T.generalLinearLocallyCompactSpace n
    letI := T.generalLinearNonarchimedean n
    ∀ (L : TableLevi B F.Carrier H H' m) (ρ : SmoothRep.{0,u,max u r} ℂ (GeneralLinear m F.Carrier))
      {M N : Type g} [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
      (A : ParabolicModel (B.Y.group H).X (M × N)) (q : A.P → GeneralLinear n F.Carrier)
      {Y : Type (max u r)} [AddCommGroup Y] [Module ℂ Y] (θ : Representation ℂ M Y)
      (S : SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier)),
    Along θ S.representation (fun z => (A.project z).1) q →
    StarOrdinaryProjection.Face L (m*(Δ.length-1)) A q →
    L.HeadCoordinates ρ A θ S (LastTensor Δ (n := n) ρ)

end Langlands.Endoscopy.CoTempered
