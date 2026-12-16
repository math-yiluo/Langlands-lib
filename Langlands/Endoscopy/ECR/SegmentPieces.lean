import Langlands.Endoscopy.ECR.SegmentDerivative
import Langlands.Endoscopy.ECR.SymmetricTensor
import Langlands.Representation.IrreducibleLine

/-! # The three descending pieces in a symmetric segment Jacquet module -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear OrdinarySelection
universe v w

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {n d m p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]

local notation "𝒟" => ({} : E.TopologicalData)

private theorem orderedPieces {A : SmoothRep.{0,v,max v w} ℂ (GeneralLinear n E.Carrier)}
    (J : SegmentModel.{v,w} 𝒟 A) (B : BlockShape n) :
    Subsingleton (B.JacquetModule A.representation) ∨
      ∃ (k : Fin B.length → ℕ)
        (X : ∀ i, Simple.{v,max v w} (GeneralLinear (B.size i) E.Carrier))
        (L : ∀ i, SegmentModel.{v,w} 𝒟 (X i).obj),
        (∀ i, B.size i = J.seg.rank * k i) ∧ (∑ i, k i) = J.seg.length ∧
        (∀ i, (L i).seg.length = k i) ∧
        (∀ i, (L i).seg.base = J.seg.member
          (J.seg.length - (∑ j : Fin B.length with j < i, k j) - k i)) ∧
        Nonempty (((𝒟).normalizedJacquet B A.representation).Equiv
          (B.blockTensor fun i => (X i).obj.representation)) := by
  obtain ⟨Δ,rfl,h⟩ := J
  rcases Classification.segmentQuotientJacquetFactors.{v,w} E 𝒟 Δ A h B with
    hz | ⟨k,Γ,hdeg,σ,_,hs,ht,hl,hb,hq,he⟩
  · exact Or.inl hz
  let L (i) : SegmentModel.{v,w} 𝒟 (σ i) := ⟨Γ i,hdeg i,hq i⟩
  let X (i) : Simple.{v,max v w} (GeneralLinear (B.size i) E.Carrier) :=
    ⟨σ i,(L i).simple,(finiteLengthAdmissibility E 𝒟).1 _ (σ i) (L i).finite⟩
  exact Or.inr ⟨k,X,L,hs,ht,hl,hb,he⟩

/-- The middle representation when the outside pieces exhaust the segment. -/
def emptyMiddle (E : PadicField.{v} p)
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier] :
    Simple.{v,max v w} (GeneralLinear 0 E.Carrier) := by
  let A := ({} : E.TopologicalData).binaryProductUnit.{v,max v w}
  have hi : A.IsIrreducible := Representation.isIrreducible_of_complex_finrank_eq_one
    A.representation ((ULift.moduleEquiv (R := ℂ) (M := ℂ)).finrank_eq.trans (Module.finrank_self ℂ))
  exact ⟨A,hi,(finiteLengthAdmissibility E {}).1 _ A
    (SmoothRep.hasFiniteLength_of_isIrreducible hi)⟩

variable (hd : 0 < d) {U : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (d+m+d) E.Carrier)}
    (J : SegmentModel.{v,w} ({} : E.TopologicalData) U)

/-- The outside segments of equal length `q`, separated by `t` members. -/
structure SegmentPieces (hd : 0 < d) (J : SegmentModel.{v,w} 𝒟 U) where
  q : ℕ
  t : ℕ
  outerRank : d = J.seg.rank * q
  middleRank : m = J.seg.rank * t
  total : q + t + q = J.seg.length
  high : Simple.{v,max v w} (GeneralLinear d E.Carrier)
  low : Simple.{v,max v w} (GeneralLinear d E.Carrier)
  middle : Simple.{v,max v w} (GeneralLinear m E.Carrier)
  upper : SegmentModel.{v,w} 𝒟 high.obj
  lower : SegmentModel.{v,w} 𝒟 low.obj
  upperLength : upper.seg.length = q
  lowerLength : lower.seg.length = q
  upperBase : upper.seg.base = J.seg.member (q + t)
  lowerBase : lower.seg.base = J.seg.base
  interior : (∃ h : m = 0, (h ▸ middle) = emptyMiddle.{v,w} E) ∨
    ∃ C : SegmentModel.{v,w} 𝒟 middle.obj, C.seg.length = t ∧ C.seg.base = J.seg.member q
  equiv : (jacquet hd 𝒟 U).representation.Equiv (pair (pair high low) middle).obj.representation

variable {hd J} in
def SegmentPieces.toPair (P : SegmentPieces hd J) : JacquetPair hd U :=
  ⟨pair P.high P.low,P.middle,P.equiv⟩

/-- Read off the two ends and the interior of a segment quotient from the ordered
Jacquet factorization, whenever the symmetric Jacquet module is nonzero. -/
theorem SegmentModel.pieces : Subsingleton (jacquet hd 𝒟 U) ∨ Nonempty (SegmentPieces hd J) := by
  cases m with
  | zero =>
    rcases orderedPieces J (blocks hd 0) with hz | ⟨k,X,L,hs,ht,hl,hb,⟨e⟩⟩
    · exact Or.inl hz
    have hk : k 1 = k 0 := Nat.eq_of_mul_eq_mul_left J.seg.rank_pos
      ((hs 1).symm.trans (hs 0))
    change (∑ i : Fin 2, k i) = J.seg.length at ht
    rw [Fin.sum_univ_two,hk] at ht
    refine Or.inr ⟨k 0,0,hs 0,(Nat.mul_zero _).symm,by simpa using ht,
      X 0,X 1,emptyMiddle E,L 0,L 1,hl 0,(hl 1).trans hk,?_,?_,Or.inl ⟨rfl,rfl⟩,?_⟩
    · rw [hb 0]
      simp [← ht]
    · rw [hb 1]
      have h : (∑ j : Fin 2 with j < 1, k j) = k 0 := by
        simp [Finset.sum_filter]
      rw [h,hk,← ht,Nat.add_sub_cancel_left,Nat.sub_self,J.seg.member_zero]
    · exact (BinaryTensor.compEquiv e (coordinates hd E.Carrier 0).symm.toMonoidHom).trans
        (doubleEquiv hd (fun i => (X i).obj.representation))
  | succ m =>
    rcases orderedPieces J (blocks hd (m+1)) with hz | ⟨k,X,L,hs,ht,hl,hb,⟨e⟩⟩
    · exact Or.inl hz
    have hk : k 2 = k 0 := Nat.eq_of_mul_eq_mul_left J.seg.rank_pos
      ((hs 2).symm.trans (hs 0))
    change (∑ i : Fin 3, k i) = J.seg.length at ht
    rw [Fin.sum_univ_three,hk] at ht
    refine Or.inr ⟨k 0,k 1,hs 0,hs 1,ht,X 0,X 2,X 1,L 0,L 2,hl 0,(hl 2).trans hk,
      ?_,?_,Or.inr ⟨L 1,hl 1,?_⟩,?_⟩
    · rw [hb 0]
      simp [← ht]
    · rw [hb 2]
      have h : (∑ j : Fin 3 with j < 2, k j) = k 0 + k 1 := by
        simp [Finset.sum_filter, Fin.sum_univ_three, show (1 : Fin 3) < 2 by decide]
      rw [h,hk,← ht,Nat.add_sub_cancel_left,Nat.sub_self,J.seg.member_zero]
    · rw [hb 1]
      have h : (∑ j : Fin 3 with j < 1, k j) = k 0 := by
        simp [Finset.sum_filter]
      rw [h,← ht,Nat.add_sub_cancel,Nat.add_sub_cancel]
    · exact (BinaryTensor.compEquiv e (coordinates hd E.Carrier (m+1)).symm.toMonoidHom).trans
        (tripleEquiv hd m (fun i => (X i).obj.representation))

end Langlands.Endoscopy.ECR.SymmetricBlocks
