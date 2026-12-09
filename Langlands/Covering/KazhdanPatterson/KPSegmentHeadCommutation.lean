import Langlands.Covering.KazhdanPatterson.KPProductSocleTransfer
import Langlands.Covering.KazhdanPatterson.KPSegmentUnlinkedCases

/-! # Commutation of the cosocles of two segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection
    ((K r).pointwiseMul (KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option hygiene false in
local notation "Pair" => IsKPPairProduct (hn := hn) (hA := hA)
  (K := K) (H := H) (c := c) (D := D) (ε := ε)

variable (hn hA K H c D ε) in
omit [NeZero n] in
/-- Each ordered product of the two supplied segment cosocles is irreducible
and also realizes the reversed product at its outer central character. -/
def KPSegmentHeadsCommute (A B : Seg) : Prop :=
  ∀ (ωA : Char A.val.degree) (ωB : Char B.val.degree)
    (LA : 𝓡 A.val.degree) (LB : 𝓡 B.val.degree),
    IsKPSegmentHead hn hA K H c D ε A.val ωA LA →
    IsKPSegmentHead hn hA K H c D ε B.val ωB LB →
    ∀ {N : ℕ} (h : A.val.degree + B.val.degree = N) (ω : Char N) (P : 𝓡 N),
      Pair A.val.degree_pos B.val.degree_pos h LA LB ω P →
      IsKPCommutingProduct hn hA K H c D ε A.val.degree_pos B.val.degree_pos
        h ((Nat.add_comm _ _).trans h) LA LB ω P

variable (hn hA K H c D ε) in
omit [NeZero n] in
/-- Commutation for the cosocle of the inner segment followed by the cosocle
of a weakly containing segment of the same base rank. -/
def KPNestedSegmentHeadsCommuteFor : Prop :=
  ∀ A B : Seg, B.val.rank = A.val.rank → B.IsWeaklyContainedIn A →
    KPSegmentHeadsCommute hn hA K H c D ε B A

end Langlands.KazhdanPatterson
