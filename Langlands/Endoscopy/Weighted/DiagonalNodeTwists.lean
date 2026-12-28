import Langlands.Endoscopy.Weighted.DiagonalTwistSum
import Langlands.Endoscopy.Weighted.FineStableReconstruction

/-! # The character fibres of the trivial datum at an induced node -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard Langlands.Ngo.Nonstandard
open CentralProjection ToralMonodromy Multiplicative
open scoped ValuativeRel Classical
open EndoscopicLifts
attribute [local instance] CorootSystem.ellipticFintype

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000

variable {D : BasedDatum}

namespace RootInduction.DiagonalModel.FiniteLift
universe u v
variable {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : LeviSpaces ι V} {C : R.Cuts ι} (H : C.Centers G) (L : ι)

/-- The same group of twists serves every induced node. -/
abbrev NodeTwist := (originalSystem D ρ).center S ⧸ U.neutral.subgroupOf ((originalSystem D ρ).center S)

open private toRange from Langlands.Endoscopy.Weighted.DiagonalFineTwists

/-- Twists of the trivial datum as characters from the fixed endoscopic centre. -/
def nodeTwistEquiv : U.NodeTwist ≃* U.fineCenter.range :=
  toRange U.fineCenter U.fineCenter_ker

theorem nodeTwistEquiv_mk (z : (originalSystem D ρ).center S) :
    (U.nodeTwistEquiv (QuotientGroup.mk z)).val = U.fineCenter z := rfl

/-- The inverse of a central twist is the coefficient character for the trivial datum. -/
def nodeCharacter (z : U.NodeTwist) : AddChar (LinearMap.ker U.globalDegree) ℂ :=
  asAddChar (U.nodeTwistEquiv z).val⁻¹

theorem nodeCharacter_eq (z : U.NodeTwist) {y : LinearMap.ker U.globalDegree}
    (hy : y ∈ U.fineRelations S) : U.nodeCharacter z y = 1 := by
  have ht := (U.mem_fineCenter_range _).mp (U.nodeTwistEquiv z).property y hy
  change ((U.nodeTwistEquiv z).val⁻¹ (ofAdd y) : ℂ) = 1
  rw [MonoidHom.inv_apply, ht, inv_one, Units.val_one]

variable (q d : ℕ) (f : Node S → ℂ) (c : ℂ) (hc : c ≠ 0)

/-- Pull a common fine table on nodes back along the original elliptic parameters. -/
def sharedTraces : H.coset.TraceData L :=
  U.summedTraces H L q d (fun s => f (H.coset.node L s.1.val)) c hc

local notation "A" => U.sharedTraces H L q d f c hc
variable (P : Node S) (hp : (U.sharedTraces H L q d f c hc).Eligible P)

/-- Character of the twist of a refined elliptic parameter at an eligible node. -/
def nodeIndexCharacter (s : ((A).nodeRefinement P hp).Fine) :
    Multiplicative (LinearMap.ker U.globalDegree) →* ℂˣ :=
  (U.nodeTwistEquiv (((A).nodeCenters P).twist ((A).nodeRefinement P hp) s)).val

private theorem trivial_twist_eq_iff {I T : Type*} [CommGroup T] {D : CorootSystem I T}
    {M : Set I} {P : Node M} (Z : (D.lifts P).TraceCenters) (Y : (D.lifts P).Refinement)
    (hu : Y.U ≤ Z.U) (s : Y.Fine) (z : D.center M) :
    Z.twist Y s = QuotientGroup.mk z ↔
      ∃ u : Z.U, QuotientGroup.mk (z.val * u.val) = s.2.val.val := by
  rw [Z.twist_eq_iff Y hu s z]
  simp only [CorootSystem.lifts, CorootSystem.parameters, one_mul]

theorem nodeIndexCharacter_eq_iff (s : ((A).nodeRefinement P hp).Fine)
    (z : (originalSystem D ρ).center S) :
    U.nodeIndexCharacter H L q d f c hc P hp s = U.fineCenter z ↔
      ∃ u : U.neutral, QuotientGroup.mk (z.val * u.val) = s.2.val.val := by
  let Z := (A).nodeCenters P
  let Y := (A).nodeRefinement P hp
  have hu : Y.U ≤ Z.U := U.refinement_le H L
  have ht : U.nodeIndexCharacter H L q d f c hc P hp s = U.fineCenter z ↔
      Z.twist Y s = QuotientGroup.mk z := by
    rw [← U.nodeTwistEquiv_mk, nodeIndexCharacter, ← Subtype.ext_iff,
      U.nodeTwistEquiv.injective.eq_iff]
    rfl
  exact ht.trans (trivial_twist_eq_iff Z Y hu s z)

/-- Refined elliptic parameters with prescribed central character. -/
abbrev nodeTwistFibre (z : U.NodeTwist) :=
  {s : ((A).nodeRefinement P hp).Fine //
    U.nodeIndexCharacter H L q d f c hc P hp s = (U.nodeTwistEquiv z).val}

/-- The fine trace sum in an endoscopic central character at an eligible node. -/
def nodeTwistSum (z : U.NodeTwist) : ℂ :=
  ∑ s : U.nodeTwistFibre H L q d f c hc P hp z,
    (q : ℂ) ^ (d * (P.val.ncard - ((originalSystem D ρ).child P s.val.1.val).val.ncard)) *
      f ((originalSystem D ρ).child P s.val.1.val)

/-- Collect the node table by character on the eligible part of the coroot tower. -/
def nodeSums : (A).NodeTraces where
  refines := U.refinement_le H L
  fine := f
  initial _ := rfl
  coarse P z := if hp : (A).Eligible P then U.nodeTwistSum H L q d f c hc P hp z else 0

theorem nodeSums_decomposition : (U.nodeSums H L q d f c hc).Decomposition q d := by
  intro P hp z
  change (if h : (A).Eligible P then U.nodeTwistSum H L q d f c hc P h (QuotientGroup.mk z)
    else 0) = _
  rw [dite_eq_left hp, nodeTwistSum]
  let e : U.nodeTwistFibre H L q d f c hc P hp (QuotientGroup.mk z) ≃
      {s : ((A).nodeRefinement P hp).Fine // ∃ u : U.neutral,
        QuotientGroup.mk (z.val * u.val) = s.2.val.val} :=
    Equiv.subtypeEquivRight fun s => U.nodeIndexCharacter_eq_iff H L q d f c hc P hp s z
  exact Fintype.sum_equiv e
    (fun s => (q : ℂ) ^ (d * (P.val.ncard - ((originalSystem D ρ).child P s.val.1.val).val.ncard)) *
      f ((originalSystem D ρ).child P s.val.1.val)) _ fun _ => rfl

theorem nodeSums_ordinary_iff (K : Node S → ℂ) :
    (U.nodeSums H L q d f c hc).Ordinary q d K ↔
      ∀ P (hp : (A).Eligible P) z, U.nodeTwistSum H L q d f c hc P hp z =
        c * (q : ℂ) ^ (d * P.val.ncard) / Nat.card (LinearMap.ker U.globalDegree) * K P := by
  rw [← U.neutral_index]
  unfold LeviCoset.TraceData.NodeTraces.Ordinary
  refine forall_congr' fun P => forall_congr' fun hp => forall_congr' fun z => ?_
  simp only [nodeSums, dite_eq_left hp]
  rfl

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
