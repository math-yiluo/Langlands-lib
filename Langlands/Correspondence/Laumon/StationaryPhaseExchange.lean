import Langlands.Correspondence.Laumon.StationaryPhaseNearbyExchange
import Langlands.Correspondence.Laumon.StationaryPhaseTargetComparison
import Langlands.Tactic.AbstractDefinitionalEquality

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian


namespace Langlands.Henniart.Laumon

section Exchange

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "f" => fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
local notation "ι" => endStrictRingHom k
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing k)))

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Keep the derived functors and the nearby exchange opaque while identifying their components. -/
local elab "exact_derived " e:term : tactic => withMainContext do
  let goal ← getMainGoal
  let proof ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← instantiateMVars proof
  let result ← Langlands.Tactic.castWithOpaque #[``Functor.leftDerivedFunctor,
    ``Functor.rightDerivedFunctor, ``NearbyCyclesModel.nearbyCycles,
    ``NearbyCyclesModel.Hom.pushforwardExchange] proof (← goal.getType)
  goal.assign result
  replaceMainGoal []

open Lean Meta in
private def exactIsIsoFactors (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let .const ``IsIso us := t.getAppFn | throwError "Expected an invertibility goal"
  let #[C, cat, _, _, m] := t.getAppArgs | throwError "Malformed invertibility goal"
  unless m.isAppOfArity ``CategoryStruct.comp 7 do
    throwError "Expected a composite morphism"
  let #[_, _, A, B, D, l, r] := m.getAppArgs | throwError "Malformed composite morphism"
  let hl ← mkFreshExprMVar (mkAppN t.getAppFn #[C, cat, A, B, l]) .syntheticOpaque
  let hr ← mkFreshExprMVar (mkAppN t.getAppFn #[C, cat, B, D, r]) .syntheticOpaque
  g.assign (mkAppN (mkConst ``IsIso.comp_isIso' us) #[C, cat, A, B, D, l, r, hl, hr])
  pure [hl.mvarId!, hr.mvarId!]

set_option allowUnsafeReducibility true in
attribute [local reducible] chartVanishingTriangle chosenCoconeTriangle in
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory in
set_option maxHeartbeats 60000 in
/-- The exchange is invertible when the trait restriction and the nearby-to-vanishing map are. -/
theorem isIso_infiniteFourierExchange
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hT : IsIso (infiniteFourierTraitRestrictionMap ℓ ψ K))
    (hV : IsIso (chartVanishingTriangle Λ f
      (strictChartPullback Λ ι f (infiniteFourierChartKernel ℓ ψ K))).mor₂) :
    IsIso (infiniteFourierExchange ℓ ψ K) := by
  dsimp only [infiniteFourierExchange]
  run_tac Lean.Elab.Tactic.liftMetaTactic exactIsIsoFactors
  rotate_left
  · run_tac Lean.Elab.Tactic.liftMetaTactic exactIsIsoFactors
    · exact_derived (isIso_infiniteFourierPushforwardExchange ℓ ψ K)
    · refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
      as_aux_lemma =>
        dsimp only [infiniteFourierChartVanishingCycles, vanishingCycles, chartVanishingCycles]
        with_reducible_and_instances exact hV
  · refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    as_aux_lemma => exact isIso_infiniteFourierTargetComparison ℓ ψ K hT

/-- Trait restriction and chart acyclicity make the exchange invertible for a nontrivial
character. -/
theorem isIso_infiniteFourierExchange_of_traitRestriction_of_acyclicity
    (hT : ArithmeticFourierTraitRestrictionStatement.{u})
    (hA : InfiniteFourierChartAcyclicityStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsIso (infiniteFourierExchange ℓ ψ K) := by
  exact isIso_infiniteFourierExchange ℓ ψ K (((hT k ℓ ψ).2.2.2.2 K).1)
    (isIso_infiniteFourierChartVanishingTriangle_mor₂ ℓ hA ψ hψ K)

end Exchange

/-- The special-fibre exchange of stationary phase is invertible given the additive Fourier
trait restriction and the chart acyclicity at infinity. -/
def InfiniteFourierExchangeReductionStatement : Prop :=
  ArithmeticFourierTraitRestrictionStatement.{u} → InfiniteFourierChartAcyclicityStatement.{u} →
    ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
      (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
      ∀ (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
        IsIso (infiniteFourierExchange ℓ ψ K)

/-- Trait restriction and chart acyclicity imply that the special-fibre exchange is invertible. -/
theorem infiniteFourierExchangeReduction : InfiniteFourierExchangeReductionStatement.{u} := by
  intro hT hA k _ _ ℓ _ _ ψ hψ K
  exact isIso_infiniteFourierExchange_of_traitRestriction_of_acyclicity ℓ hT hA ψ hψ K

end Langlands.Henniart.Laumon
