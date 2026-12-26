import Langlands.Endoscopy.Weighted.DiagonalLowerDiscriminant
import Langlands.Endoscopy.Weighted.DiagonalOrders

/-! # A uniform discriminant bound at the retained place -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo PrimeDescent LocalField InvariantCoordinates MvPolynomial toralCoordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

universe u v
variable {D : BasedDatum} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

theorem RootJetDepth.rootProduct_le {K : Type*} [Field K] {v : AddValuation K (WithTop ℝ)}
    {Y : ToralPoint D K} {n : ℕ} (h : RootJetDepth v Y n) :
    v Y.rootProduct ≤ Nat.card D.I • ((n : ℝ) : WithTop ℝ) := by
  classical
  let := Fintype.ofFinite D.I
  have bound (s : Finset D.I) : v (∏ i ∈ s, Y (D.datum.root i)) ≤
      s.card • ((n : ℝ) : WithTop ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp [v.map_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, v.map_mul, Finset.card_insert_of_notMem hi, succ_nsmul, add_comm]
      exact add_le_add ih (h i).le
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact bound Finset.univ

theorem PrimeDescent.UnramifiedStage.ToralMatch.upperDepth {Q : UnramifiedStage F}
    [Algebra F (SeparableClosure Q.K)] [IsScalarTower F Q.K (SeparableClosure Q.K)]
    {n : ℕ} {X : ToralPoint D (SeparableClosure F)} {Y : ToralPoint D (SeparableClosure Q.K)}
    (hm : Q.ToralMatch n X Y) :
    RootJetDepth (algebraicExtensionAddValuation Q.K (SeparableClosure Q.K)) Y n := by
  intro i
  refine lt_of_not_ge fun h => (hm.roots i).not_ge ?_
  rw [← hm.root_eq, ← Q.valuation_ge_nat_iff, pullValues_apply]
  exact h

namespace RootInduction.DiagonalModel
variable {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {E : RootInduction ρ σ S M}
    {π : UnramifiedQuotient F Γ} {r : ℕ} [NeZero r] (B : E.DiagonalModel π r)
    {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x)

/-- The ambient order at the marked point of the first quotient chart. -/
def retainedOrder (hx : J.Sections m x) : WithTop ℝ :=
  algebraicExtensionAddValuation F (SeparableClosure F)
    (B.twist.localChart true (B.lowerDiscriminant true hx).val)

variable {B}

theorem retainedOrder_eq {b : RegularParameter π ρ S} (hb : B.Represents x b)
    {Y : ToralPoint D (SeparableClosure F)} (hy : toralOrbit S Y = b.val) :
    B.retainedOrder hx = algebraicExtensionAddValuation F (SeparableClosure F) Y.rootProduct := by
  rw [retainedOrder, lowerDiscriminant_apply, comp_aeval_apply]
  exact congrArg _ (E.aeval_ambientDiscriminant B.data.T (hb Y hy))

theorem retainedOrder_le {b : RegularParameter π ρ S} (hb : B.Represents x b)
    {Y : ToralPoint D (SeparableClosure F)} (hy : toralOrbit S Y = b.val) {n : ℕ}
    (hd : RootJetDepth (algebraicExtensionAddValuation F (SeparableClosure F)) Y n)
    (hn : n ≤ N) : B.retainedOrder hx ≤ Nat.card D.I • ((N : ℝ) : WithTop ℝ) := by
  rw [retainedOrder_eq hx hb hy]
  apply RootJetDepth.rootProduct_le
  exact fun i => (hd i).trans_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hn))

end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
