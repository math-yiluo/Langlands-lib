import Langlands.Endoscopy.Weighted.DiagonalClassCharacter
import Langlands.Endoscopy.Weighted.DiagonalBranchLift
import Langlands.Endoscopy.Weighted.DecomposedCharacter

/-! # Evaluation of the global inverse character at an auxiliary branch -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.FiniteLift
open Nonstandard Ngo InvariantCoordinates MvPolynomial
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {Δ : Type*} [Group Δ] [Finite Δ]
    {ε : UnramifiedQuotient K Δ} [Algebra B.k (SeparableClosure K)] (P : B.Branch ε)

open _root_.AlgebraicGeometry GroupScheme Langlands.Ngo.Nonstandard

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}
    {b : RegularParameter ε (ρ.comp (B.twist.d.comp P.deck)) S}

namespace BranchLift
variable {U P} (Y : U.BranchLift P)
    {C : LocalLevi ε (σ.comp (B.twist.d.comp P.deck)) M} {H : LocalLieFamily C e}

/-- For the original Levi, enlarge the endoscopic action without changing its weight maps. -/
def originalAction : ToralGaloisAction ((σ.comp (B.twist.d.comp P.deck)).comp ε.proj) M Y.vector :=
  Y.localAction.enlarge R.subset (fun τ => R.weight_twist (B.twist.d (P.deck (ε.proj τ))))

theorem actsThrough (hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure K))
    (A : H.OrdinaryChart (R.localImage (B.twist.d.comp P.deck) b) Y.vector) :
    A.ActsThrough U.lift.descent.datumAction := by
  intro τ
  refine ⟨Y.restriction τ, ?_⟩
  rw [U.lift.descent.datumAction_weight]
  exact Y.originalAction.latticeAction_eq Y.regular hW (A.chart (conjugateToralChart _ _ _ _ _)) τ

end BranchLift

variable {I : InducedDiagram R} {p : ℕ} [Fact p.Prime] [CharP Q p] [CharP K p]
    {L : R.LocalData I π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
    {hc : R.HasChamber}
    {Z : ToralPoint D (SeparableClosure Q)} {N m : ℕ} {J : B.Jet Z N} (hx : J.Sections m x)
    (X : L.DecomposedPlace hw hg hc ε (B.twist.d.comp P.deck))
    (hb : R.endoscopicChart.Represents (point B.data.T (P.values x)) b)

/-- The rational class of the original local Levi, transported to the global degree kernel. -/
def branchClass : (X.U.family.data (R.localImage (B.twist.d.comp P.deck) b)).C →
    LinearMap.ker U.globalDegree :=
  have hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure K) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (SeparableClosure K) p]
  let Y := (U.branchLift_nonempty P hx).some
  let A := (X.isCharacter b _ (Y.orbit hW hb)).1.some
  U.localClass A (Y.actsThrough hW A)

theorem eval_branchClass (c : (X.U.family.data (R.localImage (B.twist.d.comp P.deck) b)).C) :
    X.character b c = U.classCharacter (U.branchClass P hx X hb c) := by
  have hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure K) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (SeparableClosure K) p]
  let Y := (U.branchLift_nonempty P hx).some
  let h := X.isCharacter b _ (Y.orbit hW hb)
  exact U.eval_localClass h.1.some (Y.actsThrough hW h.1.some) (h.2 h.1.some) c

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.FiniteLift
