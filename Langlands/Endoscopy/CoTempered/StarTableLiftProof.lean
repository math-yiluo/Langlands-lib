import Langlands.Endoscopy.CoTempered.StarTableLift
import Langlands.Endoscopy.CoTempered.StarTableQuotientProof
import Langlands.Representation.Aubert.General.NormalizedFrobeniusAdjunction

/-! # Frobenius reciprocity at a positive Jacquet entry -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear MixedProductTensor
open FrobeniusAdjunction StarTableQuotient WeylBranchPieces
open scoped Classical TensorProduct
universe t v k i g r o w u

namespace StarTableLift

set_option maxHeartbeats 1200000 in
/-- A quotient to a nonzero tensor gives a positive induction count by the
normalized Frobenius isomorphism for the very same subgroups. -/
theorem positive {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {n : ℕ} (L : TableLevi B E H H' n) (h : L.LiftConditions)
    (π : B.S.Irr H) (ρ : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (hi : ρ.IsIrreducible)
    (b : B.S.Irr H')
    (q : (jacquet L ((B.Y.group H).model π)).representation.IntertwiningMap
      (tensor L ρ ((B.Y.group H').model b))) (hq : Function.Surjective q)
    (m : ℕ) (hm : HasJordanHolderMultiplicity (L.induced ρ b).obj
      ((B.Y.group H).model π).obj m) : 0 < m := by
  let := LocalGroup.isNonarchimedean (B.Y.group H)
  have nz : q ≠ 0 := by
    intro he
    obtain ⟨x,hx⟩ := CentralCharacterQuotient.exists_ne_zero_of_isIrreducible hi
    obtain ⟨y,hy⟩ := CentralCharacterQuotient.exists_ne_zero_of_isIrreducible
      b.val.exists_eq.choose_spec.choose
    obtain ⟨v,hv⟩ := hq (x ⊗ₜ[ℂ] y)
    have hxy : x ⊗ₜ[ℂ] y ≠ 0 := TensorMultiplicity.tmul_ne_zero hx hy
    apply hxy
    rw [← hv, he]
    rfl
  let A := (B.Y.group H).model π
  let C := SmoothRep.pullback L.equiv (externalObj (ρ, (B.Y.group H').model b))
  let f := (homIntertwiningEquiv ((jacquetFunctor L.decomp L.closed).obj A) C).symm
  let F := (FrobeniusAdjunction.normalizedFrobeniusEquiv L.decomp L.closed h.1 A C).symm
  let g := homIntertwiningEquiv A (L.induced ρ b)
  apply SimpleMapMultiplicityDetectionProof.positive_of_simple_map
    π.val.exists_eq.choose_spec.choose m hm
  exact Or.inl ⟨g (F (f q)), g.map_ne_zero_iff.mpr
    (F.map_ne_zero_iff.mpr (f.map_ne_zero_iff.mpr nz))⟩

end StarTableLift

set_option maxHeartbeats 1400000 in
theorem starTableLift : StarTableLiftStatement.{t,v,k,i,g,r,o,w,u} := by
  intro V _ _ K B E _ T
  let := T.topology
  intro W D ρ d hn hi hc hl jac I hj hI p hp
  obtain ⟨H,π⟩ := p
  obtain ⟨⟨H',a⟩,ha⟩ := Finsupp.support_nonempty_iff.mpr hp
  have hm := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
  have h := hj ρ d ⟨H,π⟩ ⟨H',a⟩
  cases eq : D.levi H (D.rank ρ) H' with
  | none =>
    simp only [TableJacquetData.Count,eq] at h
    exact False.elim (hm.ne' h)
  | some L =>
    simp only [TableJacquetData.Count,eq] at h
    have cond := hl H H' L eq
    obtain ⟨b,⟨q,hq⟩,hb⟩ := starTableQuotient T L hn ((B.Y.group H).model π)
      (D.seg ρ d) a (cond.2 π) hi hc _ hm h
    have h₁ := hj ρ d ⟨H,π⟩ ⟨H',b⟩
    have h₂ := hI ⟨H',b⟩ ⟨H,π⟩
    simp only [TableJacquetData.Count,eq] at h₁
    simp only [TableJacquetData.InductionCount,eq] at h₂
    exact ⟨⟨H',b⟩, Finsupp.single_le_iff.mpr (hb _ h₁),
      Finsupp.single_le_iff.mpr (StarTableLift.positive L cond π (D.seg ρ d) hi b q hq _ h₂)⟩

end Langlands.Endoscopy.CoTempered
