import Langlands.Endoscopy.ECR.PairedLoss

/-! # Isolating the order of a single support loss -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open Aubert Aubert.SupportGrading PadicField.TopologicalData GeneralLinear
universe v w

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{v} p) (T : E.TopologicalData)
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier _ T.topology)
    (hx : BinaryProductExactnessStatement.{v,w} E T) (hl : GradedInductionRingLawsStatement E T hx)

local notation "χ" => supportTwist E T hx hl
local notation "Λ" => expansion E T hx hl (gradedDerivativeRingHom E T ψ hx hl)
local notation "ι" => gradedInclusion E T
local notation "δ" => supportDeletion E T ψ hx hl

/-- The additive rank function on virtual cuspidal supports. -/
def degreeRank : (T.CuspidalDatum.{w,v} →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom (fun ρ => AddMonoidHom.mulRight (ρ.rank : ℤ))

theorem degreeRank_single (ρ : T.CuspidalDatum.{w,v}) :
    degreeRank E T (Finsupp.single ρ 1) = ρ.rank := by
  rw [degreeRank,Finsupp.liftAddHom_apply_single,AddMonoidHom.mulRight_apply,one_mul]

theorem degreeRank_support (s : Multiset T.CuspidalDatum.{w,v}) :
    degreeRank E T (supportDegree T s) = ((s.map CuspidalDatum.rank).sum : ℕ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add,supportDegree_add,map_add,supportDegree_singleton,
      degreeRank_single,ih,Multiset.map_add,Multiset.sum_add]
    simp

theorem degreeRank_of_irreducible {n : ℕ}
    (A : letI := T.topology; SmoothRep.{0,v,max v w} ℂ (GeneralLinear n E.Carrier))
    (hA : letI := T.topology; A.IsIrreducible) :
    degreeRank.{v,max v w} E T (supportDegree T (T.supercuspidalSupport A)) = n := by
  rw [degreeRank_support,(isSupercuspidalSupport_supercuspidalSupport' A hA).sum_rank]

/-- From a class of possible outputs, take the part whose support differs
from the given input degree `c` by precisely the datum `ρ`. -/
def lossPart (c : T.CuspidalDatum.{max v w,v} →₀ ℤ) (ρ : T.CuspidalDatum.{max v w,v}) :
    letI := T.topology
    Module.End ℤ (GradedGrothendieckGroup.{v,w} E T) := by
  letI := T.topology
  letI := gradedInductionRing E T hx hl
  let f : GradedGrothendieckGroup.{v,w} E T →+ GradedGrothendieckGroup.{v,w} E T :=
    { toFun := fun x => (χ (-1) x * AddMonoidAlgebra.single c 1).coeff (Finsupp.single ρ 1)
      map_zero' := by simp
      map_add' := by intros; rw [map_add,add_mul,AddMonoidAlgebra.coeff_add]; rfl }
  exact f.toIntLinearMap

local notation "L" => lossPart E T hx hl

variable (c : T.CuspidalDatum.{max v w,v} →₀ ℤ) (ρ : T.CuspidalDatum.{max v w,v})

theorem lossPart_irreducible {m : ℕ}
    (A : letI := T.topology; SmoothRep.{0,v,max v w} ℂ (GeneralLinear m E.Carrier))
    (hA : letI := T.topology; A.IsIrreducible) (hL : letI := T.topology; A.HasFiniteLength) :
    letI := T.topology
    open scoped Classical in
    L c ρ (ι m (finiteLengthClass m E.Carrier A hL)) =
      if -supportDegree T (T.supercuspidalSupport A) + c = Finsupp.single ρ 1 then
        ι m (finiteLengthClass m E.Carrier A hL) else 0 := by
  classical
  let := T.topology
  let := gradedInductionRing E T hx hl
  change (χ (-1) (ι m (finiteLengthClass m E.Carrier A hL)) *
    AddMonoidAlgebra.single c 1).coeff (Finsupp.single ρ 1) = _
  rw [supportTwist_apply,supportTwistAddHom_inclusion,rankSupportTwist_irreducible E T hx hl _ A hA,
    neg_smul,one_smul,AddMonoidAlgebra.single_mul_single,mul_one,AddMonoidAlgebra.coeff_single]
  split
  next h => rw [h,Finsupp.single_eq_same]
  next h => exact Finsupp.single_eq_of_ne (Ne.symm h)

theorem lossPart_of_rank_ne {m : ℕ} (h : degreeRank E T c ≠ m + (ρ.rank : ℤ)) :
    letI := T.topology
    ∀ x, L c ρ (ι m x) = 0 := by
  let := T.topology
  intro x
  induction x using induction_irreducible (T := T) with
  | h0 => simp
  | hadd x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | hneg x hx => rw [map_neg,map_neg,hx,neg_zero]
  | hirr A hA =>
    rw [lossPart_irreducible E T hx hl c ρ A hA,ite_eq_right]
    intro he
    have hh := congrArg (degreeRank E T) he
    rw [map_add,map_neg,degreeRank_of_irreducible E T A hA,degreeRank_single] at hh
    omega

set_option maxHeartbeats 450000 in
theorem supportDeletion_irreducible {n : ℕ}
    (A : letI := T.topology; SmoothRep.{0,v,max v w} ℂ (GeneralLinear n E.Carrier))
    (hA : letI := T.topology; A.IsIrreducible) (hL : letI := T.topology; A.HasFiniteLength) :
    letI := T.topology
    δ ρ (ι n (finiteLengthClass n E.Carrier A hL)) =
      L (supportDegree T (T.supercuspidalSupport A)) ρ
        (derivativeComponent E T ψ n ρ.rank (finiteLengthClass n E.Carrier A hL)) := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  let x := finiteLengthClass n E.Carrier A hL
  let a : T.CuspidalDatum.{max v w,v} →₀ ℤ := supportDegree T (T.supercuspidalSupport A)
  change (Λ (ι n x)).coeff (Finsupp.single ρ 1) = _
  simp only [expansion,untwist,RingHom.comp_apply]
  rw [supportTwist_apply,supportTwistAddHom_inclusion,rankSupportTwist_irreducible E T hx hl 1 A hA,
    one_smul,AddMonoidAlgebra.mapRingHom_single,AddMonoidAlgebra.liftNCRingHom_single,
    AddMonoidAlgebra.of_apply,toAdd_ofAdd,gradedDerivativeRingHom_apply]
  change L a ρ (gradedDerivative E T ψ (ι n x)) = _
  rw [gradedDerivative_homogeneous,map_sum,Finset.sum_eq_single ρ.rank]
  · intro k hk hn
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [derivativeComponent_of_le E T ψ hkn]
    apply lossPart_of_rank_ne
    rw [show degreeRank E T a = n from degreeRank_of_irreducible E T A hA]
    omega
  · intro hn
    have hlt : n < ρ.rank := by simp only [Finset.mem_range] at hn; omega
    rw [derivativeComponent_of_lt E T ψ hlt,LinearMap.zero_apply,map_zero]

end Langlands.Endoscopy.ECR.SymmetricBlocks
