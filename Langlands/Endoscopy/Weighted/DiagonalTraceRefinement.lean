import Langlands.Endoscopy.Weighted.DiagonalFineTwists
import Langlands.Endoscopy.Weighted.LeviTraceExpansion
import Langlands.Endoscopy.Nonstandard.AnnihilatorQuotient

/-! # Refinement of the diagonal trace by the connected centre at a Levi cut -/


noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

variable {D : BasedDatum}

open ToralMonodromy

open CentralProjection Multiplicative

namespace ToralMonodromy
variable {Γ : Type*} [Group Γ] (σ : Γ →* D.datum.Aut) (T : Set D.I)

theorem neutral_center_finite :
    (dualNeutral D ((originalSystem D σ).center T)).IsFiniteRelIndex ((originalSystem D σ).center T) := by
  rw [center_eq_annihilator, dualNeutral_latticeAnnihilator]
  exact (annihilatorQuotient D.Y _ _ (le_latticeSaturation _)
    (isFiniteRelIndex_latticeSaturation _)).2.1

theorem neutral_center_antitone : Antitone (fun T => dualNeutral D ((originalSystem D σ).center T)) := by
  intro A B h
  dsimp only
  rw [center_eq_annihilator, center_eq_annihilator, dualNeutral_latticeAnnihilator,
    dualNeutral_latticeAnnihilator]
  have hle : corootRelations σ A ≤ corootRelations σ B :=
    Submodule.span_mono (Set.image_mono h)
  rintro κ hκ y ⟨n, hn, hy⟩
  exact hκ y ⟨n, hn, (Submodule.Quotient.mk_eq_zero _).mpr
    (hle ((Submodule.Quotient.mk_eq_zero _).mp hy))⟩

end ToralMonodromy

namespace RootInduction.Cuts.Centers
variable {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
    {R : RootInduction ρ σ S M}
variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : LeviSpaces ι V} {C : R.Cuts ι} (H : C.Centers G) (L : ι)

/-- Refine the elliptic parameters by dividing by the neutral part of the upper centre. -/
def traceRefinement : (H.coset.lifts L).Refinement where
  U := dualNeutral D (C.Z L)
  le := by
    rintro _ ⟨κ, _, rfl⟩
    exact κ.property
  finiteIndex := (neutral_center_finite σ (C.roots L)).relIndex_ne_zero

theorem traceRefinement_le : (H.traceRefinement L).U ≤ dualNeutral D ((originalSystem D σ).center M) :=
  neutral_center_antitone σ (C.contains L)

end RootInduction.Cuts.Centers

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

theorem refinement_le : (H.traceRefinement L).U ≤ U.neutral := by
  rw [U.neutral_original]
  exact H.traceRefinement_le L

variable (c : ℂ) (hc : c ≠ 0) (a : (U.traceCenters H L).Twist → ℂ)
    (b : (H.traceRefinement L).Fine → ℂ)

/-- Insert a scale and the two trace functions into the diagonal centre and refinement data. -/
def traceData : H.coset.TraceData L where
  R := H.traceRefinement L
  Z := U.traceCenters H L
  refines := U.refinement_le H L
  c := c
  nonzero := hc
  coarse := a
  fine := b

theorem traceData_atTwist_iff (z : (originalSystem D σ).center M) (s : (H.traceRefinement L).Fine) :
    (U.traceData H L c hc a b).AtTwist z s ↔
      U.twistCharacter H L (H.traceRefinement L) s = U.originalFine z :=
  (U.twistCharacter_eq_iff H L _ (U.refinement_le H L) s z).symm

theorem traceData_originalCount_iff (q d : ℕ) (J : ℂ) :
    (U.traceData H L c hc a b).OriginalCount q d J ↔
      ∀ z, a z = c * (q : ℂ) ^ (d * (C.roots L).ncard) / Nat.card (LinearMap.ker U.globalDegree) * J := by
  rw [← U.neutral_index]
  rfl

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
