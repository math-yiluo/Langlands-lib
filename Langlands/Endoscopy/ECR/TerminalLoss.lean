import Langlands.Endoscopy.ECR.LeftBlock

/-! # Rank bounds and the last ordinary support loss -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open Aubert Aubert.SupportGrading GeneralLinear Classification SmoothRep
open SmoothRep.FiniteLengthGrothendieckGroup Classification.TwoSupercuspidalPartialDerivatives
open scoped Classical
universe v w

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier _ T.topology)
    (hx : BinaryProductExactnessStatement.{v,w} E T) (hl : GradedInductionRingLawsStatement E T hx)
    (ρ : T.CuspidalDatum.{max v w,v})

local notation "ι" => gradedInclusion E T
local notation "δ" => supportDeletion E T ψ hx hl
local notation "L" => lossPart E T hx hl

private theorem lossPart_range (c : T.CuspidalDatum.{max v w,v} →₀ ℤ) (n : ℕ) :
    letI := T.topology
    ∀ x, ∃ y, L c ρ (ι n x) = ι n y := by
  let := T.topology
  intro x
  induction x using induction_irreducible (T := T) with
  | h0 => exact ⟨0, by simp⟩
  | hadd x y f g =>
    obtain ⟨u,hu⟩ := f
    obtain ⟨v,hv⟩ := g
    exact ⟨u+v, by rw [map_add,map_add,hu,hv,map_add]⟩
  | hneg x f =>
    obtain ⟨u,hu⟩ := f
    exact ⟨-u, by rw [map_neg,map_neg,hu,map_neg]⟩
  | hirr A hA =>
    rw [lossPart_irreducible E T hx hl c ρ A hA]
    split
    · exact ⟨_,rfl⟩
    · exact ⟨0,(map_zero _).symm⟩

theorem supportDeletion_of_lt {n : ℕ} (hn : n < ρ.rank) : letI := T.topology
    ∀ x, δ ρ (ι n x) = 0 := by
  let := T.topology
  intro x
  induction x using induction_irreducible (T := T) with
  | h0 => simp
  | hadd x y f g => simp only [map_add,f,g,add_zero]
  | hneg x f => simp only [map_neg,f,neg_zero]
  | hirr A hA =>
    rw [supportDeletion_irreducible E T ψ hx hl ρ A hA,derivativeComponent_of_lt E T ψ hn,
      LinearMap.zero_apply,map_zero]

/-- A single deletion takes the rank `n` summand into rank `n - ρ.rank`. -/
theorem supportDeletion_range (n : ℕ) : letI := T.topology
    ∀ x, ∃ y, δ ρ (ι n x) = ι (n - ρ.rank) y := by
  let := T.topology
  intro x
  rcases lt_or_ge n ρ.rank with hn | hn
  · exact ⟨0,by rw [supportDeletion_of_lt T ψ hx hl ρ hn,map_zero]⟩
  induction x using induction_irreducible (T := T) with
  | h0 => exact ⟨0,by simp⟩
  | hadd x y f g =>
    obtain ⟨u,hu⟩ := f
    obtain ⟨v,hv⟩ := g
    exact ⟨u+v, by rw [map_add,map_add,hu,hv,map_add]⟩
  | hneg x f =>
    obtain ⟨u,hu⟩ := f
    exact ⟨-u, by rw [map_neg,map_neg,hu,map_neg]⟩
  | hirr A hA =>
    rw [supportDeletion_irreducible E T ψ hx hl ρ A hA,derivativeComponent_of_le E T ψ hn]
    exact lossPart_range T hx hl ρ _ _ _

/-- Component of ordinary support deletion between two specified GL ranks. -/
def lossAt (n m : ℕ) : letI := T.topology
    Classes.{v,max v w} E n →ₗ[ℤ] Classes.{v,max v w} E m :=
  letI := T.topology
  (DirectSum.component ℤ ℕ (Classes.{v,max v w} E) m).comp ((δ ρ).comp (ι n))

theorem lossAt_inclusion {n m : ℕ} (h : n - ρ.rank = m) : letI := T.topology
    ∀ x, ι m (lossAt T ψ hx hl ρ n m x) = δ ρ (ι n x) := by
  subst m
  let := T.topology
  intro x
  obtain ⟨y,hy⟩ := supportDeletion_range T ψ hx hl ρ n x
  rw [lossAt,LinearMap.comp_apply,LinearMap.comp_apply,hy]
  simp only [gradedInclusion,DirectSum.component.lof_self]

theorem pairedLoss_of_lt (Δ : T.Segment.{max v w,v}) {n : ℕ}
    (hn : n < Δ.last.rank + Δ.base.rank) : letI := T.topology
    ∀ x, pairedLoss E T ψ hx hl Δ (ι n x) = 0 := by
  let := T.topology
  intro x
  rw [pairedLoss,LinearMap.comp_apply,dualDeletion,LinearMap.comp_apply,LinearMap.comp_apply,
    gradedAdjustedOperator_homogeneous]
  obtain ⟨y,hy⟩ := supportDeletion_range T ψ hx hl Δ.last n (adjustedOperator E T n x)
  rw [hy,gradedAdjustedOperator_homogeneous,supportDeletion_of_lt T ψ hx hl Δ.base
    (show n - Δ.last.rank < Δ.base.rank by have := Δ.base.rank_pos; omega)]

private theorem lossPart_zero_rank (s : Multiset T.CuspidalDatum.{max v w,v})
    {n : ℕ} (hn : n = 0) : letI := T.topology
    ∀ x, L (supportDegree T s) ρ (ι n x) = if s = {ρ} then ι n x else 0 := by
  subst n
  let := T.topology
  intro x
  induction x using induction_irreducible (T := T) with
  | h0 => simp
  | hadd x y f g => rw [map_add,map_add,f,g]; split <;> simp
  | hneg x f => rw [map_neg,map_neg,f]; split <;> simp
  | hirr A hA =>
    have h := eq_zero_of_isSupercuspidalSupport_rankZero
      (isSupercuspidalSupport_supercuspidalSupport' (T := T) A hA)
    rw [lossPart_irreducible E T hx hl _ ρ A hA,h]
    simp only [supportDegree_zero,neg_zero,zero_add,supportDegree_eq_single]

/-- Deleting all the rank from a simple class selects the specified singleton
support with multiplicity one. -/
theorem supportDeletion_terminal {n : ℕ} (hn : ρ.rank = n) : letI := T.topology
    ∀ (A : SmoothRep.{0,v,max v w} ℂ (GeneralLinear n E.Carrier)), A.IsIrreducible → ∀ hL,
      δ ρ (ι n (ofRepresentation A hL)) =
        if T.supercuspidalSupport A = {ρ} then gradedUnit E T else 0 := by
  let := T.topology
  intro A hA hL
  change δ ρ (ι n (finiteLengthClass n E.Carrier A hL)) = _
  rw [supportDeletion_irreducible E T ψ hx hl ρ A hA,hn,derivativeComponent_of_le E T ψ le_rfl,
    lossPart_zero_rank T hx hl ρ _ (Nat.sub_self n)]
  split
  next hs =>
    have h := isSupercuspidalSupport_supercuspidalSupport' (T := T) A hA
    rw [hs] at h
    have hc := T.isSupercuspidal_of_isSupercuspidalSupport_singleton h
    rw [GeneralLinear.finiteLengthClass,derivativeK0_ofRepresentation]
    apply gradedInclusion_eq_gradedUnit E T (Nat.sub_self n)
    exact (finrank_rankCast T (Nat.sub_self n) _).symm.trans
      (finrank_topDerivative T ψ (hn ▸ ρ.rank_pos : 0 < n) ⟨A,hA,hc⟩)
  next => rfl

theorem lossAt_terminal {n : ℕ} (hn : ρ.rank = n) : letI := T.topology
    ∀ (A : SmoothRep.{0,v,max v w} ℂ (GeneralLinear n E.Carrier)), A.IsIrreducible → ∀ hL,
      lossAt T ψ hx hl ρ n 0 (ofRepresentation A hL) =
        if T.supercuspidalSupport A = {ρ} then
          ofRepresentation T.binaryProductUnit (binaryProductUnit_hasFiniteLength E T) else 0 := by
  let := T.topology
  intro A hA hL
  rw [lossAt,LinearMap.comp_apply,LinearMap.comp_apply,supportDeletion_terminal T ψ hx hl ρ hn A hA,
    apply_ite (DirectSum.component ℤ ℕ (Classes.{v,max v w} E) 0),map_zero]
  simp only [gradedUnit,gradedInclusion,DirectSum.component.lof_self,GeneralLinear.finiteLengthClass]

end Langlands.Endoscopy.ECR.SymmetricBlocks
