import Langlands.Endoscopy.Weighted.OrdinaryMonodromyClass
import Langlands.Endoscopy.Weighted.DiagonalTraceRefinement
import Langlands.Endoscopy.Weighted.InducedCharacter
import Langlands.Endoscopy.Weighted.DiagonalLocalLift

/-! # Evaluation of the diagonal character on local rational classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard Langlands.Ngo.Nonstandard
open CentralProjection ToralMonodromy Multiplicative
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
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

local notation "δ" => U.lift.descent.datumAction

/-- The inverse of the inducing point, viewed in the fixed endoscopic centre. -/
def inverseCenter (R : RootInduction ρ σ S M) : (originalSystem D ρ).center S :=
  ⟨R.κ⁻¹, Subgroup.inv_mem _ ⟨R.fixed, fun i hi => ((R.roots i).mp hi).2⟩⟩

/-- The character used to combine local invariants on the degree-zero group. -/
def classCharacter : AddChar (LinearMap.ker U.globalDegree) ℂ :=
  asAddChar (U.fineCenter (inverseCenter R))

theorem classCharacter_project (y : D.Y) (hy : project (δ) y ∈ LinearMap.ker U.globalDegree) :
    U.classCharacter ⟨project (δ) y, hy⟩ = R.inverseValue y := by
  change (U.fineCenter (inverseCenter R) (ofAdd ⟨project (δ) y, hy⟩) : ℂ) = _
  rw [U.fineCenter_apply]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}

section AnyPlace
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {Δ : Type*} [Group Δ] [Finite Δ]
    {π' : UnramifiedQuotient K Δ} {r : Δ →* D.datum.Aut}
    {C : LocalLevi π' r M} {H : LocalLieFamily C e}
    {b : RegularParameter π' r M} {X : ToralPoint D (SeparableClosure K)}
    (A : H.OrdinaryChart b X)

/-- Local class transport for the monodromy of the chosen finite lift. -/
def localClass (h : A.ActsThrough (δ)) : (H.family.data b).C → LinearMap.ker U.globalDegree :=
  A.fineClass (δ) h U.globalDegree_kernel

theorem eval_localClass (h : A.ActsThrough (δ)) {w : (H.family.data b).C → ℂ}
    (hw : A.Evaluates w R.inverseValue) (c : (H.family.data b).C) :
    w c = U.classCharacter (U.localClass A h c) :=
  A.eval_fineClass (δ) h U.globalDegree_kernel hw U.classCharacter U.classCharacter_project c

end AnyPlace

section Distinguished
variable {C : LocalLevi π σ M} {H : LocalLieFamily C e} {b : RegularParameter π ρ S}
    (hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure Q))
    (A : H.OrdinaryChart (R.image b) U.lift.localVector)

include hW in
theorem distinguished_action : A.ActsThrough (δ) := by
  intro τ
  refine ⟨B.twist.localRestriction true F E U.T τ, ?_⟩
  rw [U.lift.descent.datumAction_weight]
  exact U.lift.latticeAction_original hW (A.chart (conjugateToralChart _ _ _ _ _)) τ

variable (hb : B.Represents x b) {w : (H.family.data (R.image b)).C → ℂ}
    (hw : R.IsCharacter H b w)

/-- The distinguished class map uses the embedding of the twisted branch. -/
def distinguishedClass : (H.family.data (R.image b)).C → LinearMap.ker U.globalDegree :=
  let A := (hw _ (U.lift.localVector_orbit hW hb)).1.some
  U.localClass A (U.distinguished_action hW A)

theorem eval_distinguishedClass (c : (H.family.data (R.image b)).C) :
    w c = U.classCharacter (U.distinguishedClass hW hb hw c) := by
  let h := hw _ (U.lift.localVector_orbit hW hb)
  exact U.eval_localClass h.1.some (U.distinguished_action hW h.1.some) (h.2 h.1.some) c

end Distinguished
end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
