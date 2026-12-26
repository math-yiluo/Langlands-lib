import Langlands.Endoscopy.Weighted.DiagonalClosedLocal
import Langlands.Endoscopy.Weighted.DiagonalBranchEvaluation
import Langlands.Endoscopy.Weighted.DiagonalJetSections

/-! # Tame branches of a diagonal model at closed points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo InvariantCoordinates MvPolynomial LocalField PrimeDescent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

universe u v
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {E : RootInduction ρ σ S M}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {r : ℕ} [NeZero r] (B : E.DiagonalModel π r)
    (p : ℕ) (s : Bool) (Q : Ideal (B.twist.P.rationalPatch s))

/-- A local field and a realization centred at a prescribed point of the cover. -/
structure ClosedBranch where
  K : Type u
  [fieldK : Field K]
  [valuationK : ValuativeRel K]
  [topologyK : TopologicalSpace K]
  [localK : IsNonarchimedeanLocalField K]
  [charK : CharP K p]
  [baseK : Algebra B.k K]
  [closureK : Algebra B.k (SeparableClosure K)]
  [towerK : IsScalarTower B.k K (SeparableClosure K)]
  Δ : Type u
  [groupΔ : Group Δ]
  [finiteΔ : Finite Δ]
  δ : UnramifiedQuotient K Δ
  realization : B.twist.P.ClosedLocal s Q δ

theorem closedBranch_nonempty [Q.IsMaximal] [Fact p.Prime] [CharP F p] :
    Nonempty (B.ClosedBranch p s Q) := by
  have : CharP B.k p := (algebraMap B.k F).charP (algebraMap B.k F).injective p
  let d := B.twist.P.closedDegree s Q
  let Z := UnramifiedStage.ofDegree F d (B.twist.P.closedDegree_pos s Q)
  have hd : Module.finrank F Z.K = d := UnramifiedStage.finrank_ofDegree F d _
  have : CharP Z.K p := charP_of_injective_algebraMap (algebraMap F Z.K).injective p
  have hc : residueCardinality Z.K =
      Nat.card (B.twist.P.deckFixed s ⧸ Q.under (B.twist.P.deckFixed s)) := by
    rw [Z.residue, hd, B.twist.P.closed_card, B.card]
  obtain ⟨_, _, _, Δ, _, _, δ, ⟨C⟩⟩ := B.twist.P.exists_closedLocal s Q Z.K p hc
  exact ⟨{ K := Z.K, Δ := Δ, δ := δ, realization := C }⟩

namespace ClosedBranch
attribute [instance] fieldK valuationK topologyK localK charK baseK closureK towerK groupΔ finiteΔ
variable {B p s Q} (C : B.ClosedBranch p s Q)

theorem tame : ¬ p ∣ Nat.card C.Δ := by
  have : CharP B.k p := (algebraMap B.k C.K).charP (algebraMap B.k C.K).injective p
  have h := B.twist.P.deck_card_unit
  rw [B.twist.P.primitive.card_rootsOfUnity, isUnit_iff_ne_zero, Ne,
    CharP.cast_eq_zero_iff B.k p] at h
  rw [C.realization.order]
  exact h

/-- The branch with the residue degree of the lower point. -/
def toBranch [Q.IsMaximal] : B.Branch C.δ where
  side := s
  deck := C.realization.deck
  chart := C.realization.chart
  injective := C.realization.injective
  integral := C.realization.integral
  equivariant := C.realization.equivariant
  degree := B.twist.P.closedDegree s Q
  cardinality := C.realization.card.trans (B.twist.P.closed_card s Q)

variable {q : Ideal (B.twist.P.rationalPatch true)} [q.IsMaximal]
  (A : B.ClosedBranch p true q) {R : TameResultant B.k D.datum E.endoscopicDatum}
  {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair}

/-- At any point of the first chart off its marked fibre, transversality gives
the local simple discriminant bound for this branch. -/
theorem simple (hq : B.twist.P.parameter true ∉ q) (hx : Transverse.{u,v,u} B R x) :
    algebraicExtensionAddValuation A.K (SeparableClosure A.K)
      (aeval (A.toBranch.values x) (E.reducedDiscriminant B.data.T R)) ≤ 1 := by
  apply hx.valuation_le_one A.realization.chart _ A.realization.integral
  · exact le_antisymm (not_lt.mp (mt (A.realization.centre _).mpr hq)) (A.realization.integral _)
  · obtain ⟨t, ht⟩ := A.realization.uniformizer
    exact ⟨t.val, ht⟩

end ClosedBranch
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
