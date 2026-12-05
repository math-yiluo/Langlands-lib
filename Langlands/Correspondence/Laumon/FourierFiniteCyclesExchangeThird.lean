import Langlands.Correspondence.Laumon.FourierFiniteCyclesComparison
import Langlands.Correspondence.Laumon.FourierFiniteCyclesExchangeIso
import Langlands.Correspondence.Laumon.VanishingCyclesNaturalProperExchange
import Langlands.Tactic.ExactModProofsReducible
import Lean.Meta.Tactic.Delta

/-!
# Third components of proper exchange along maps of arithmetic charts

For a map of arithmetic charts whose two strict chart structure maps are locally of finite type
and quasi-compact and whose strict chart map is proper, the third component of a proper exchange
of vanishing-cycles triangles is invertible at bounded constructible `ℚ̄_ℓ`-complexes.
Specialized to the strict finite Fourier chart, this is the invertibility of
the third components in clause 3 of `IsFiniteFourierStalkComparison`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open Lean Meta Elab _root_.Lean.Elab.Tactic Langlands.Tactic.ExactModProofs in
/-- Compare the two presentations of the exchange predicate after unfolding the chart aliases. -/
local elab "exact_exchange " term:term : tactic => withMainContext do
  let goal ← getMainGoal
  let originalTarget ← instantiateMVars (← goal.getType)
  let proof ← elabTerm term none
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← instantiateMVars proof
  if proof.hasExprMVar then
    throwError "the exchange proof has unassigned metavariables"
  let originalSource ← instantiateMVars (← inferType proof)
  let aliases := #[``IsFiniteFourierExchangeThird, ``finiteFourierChartModelMap,
    ``finiteFourierChartMap, ``finiteFourierChartSpecialMap, ``Ab,
    ``FiniteFourierExchangeThird, ``VanishingCyclesExchangeThird,
    ``finiteFourierChartVanishingCycles, ``vanishingCycles]
  let target ← deltaExpand originalTarget aliases.contains
  let source ← deltaExpand originalSource aliases.contains
  let (body, state) ← (rebuildReducible target source #[] true).run {}
  let parameters := state.holes.map fun hole => Expr.fvar hole.fvarId
  let mut motive := body.abstract parameters
  for hole in state.holes.reverse, index in (List.range state.holes.size).reverse do
    motive := .lam (.mkSimple s!"h{index}") (hole.type.abstractRange index parameters)
      motive .default
  let auxMotive ← mkAuxDefinition (← mkAuxDeclName `_exchangeMotive) (← inferType motive) motive
    (zetaDelta := true) (compile := false)
  let source' := mkAppN auxMotive (state.holes.map (·.termProof))
  let target' := mkAppN auxMotive (state.holes.map (·.goalProof))
  let equality := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkSort Level.zero) target'
  let result := mkApp4 (mkConst ``Eq.mp [Level.zero]) source' target equality
    (mkExpectedPropHint proof source)
  goal.assign (mkExpectedPropHint result originalTarget)
  replaceMainGoal []

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

section StrictChart

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (v : X₁ ⟶ X₂) (hv : v ≫ f₂ = f₁)
  [LocallyOfFiniteType (strictChartStructure ι f₁)] [QuasiCompact (strictChartStructure ι f₁)]
  [LocallyOfFiniteType (strictChartStructure ι f₂)] [QuasiCompact (strictChartStructure ι f₂)]
  [IsProper (strictChartMap ι v hv)]

set_option maxHeartbeats 1000000 in
/-- For a map of arithmetic charts over one base whose two strict chart structure maps are
locally of finite type and quasi-compact and whose strict chart map is proper, a third
component of a proper exchange of the vanishing-cycles triangles of a bounded constructible
`ℚ̄_ℓ`-complex is invertible. -/
theorem isIso_of_isProperExchangeThird_traitNearbyModelMap
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f₁)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι f₁))))
    (hB : boundedConstructible (condensedRingObj Λ (strictChart ι f₁)) B)
    (t : VanishingCyclesExchangeThird ι v hv Λ B)
    (ht : ∃ θ, IsVanishingCyclesProperExchange Λ (traitNearbyModelMap ι v hv)
      (traitNearbyModelMap ι v hv).commSq_i B θ ∧ θ.hom₃ = t) : IsIso t :=
  isIso_of_exists_isVanishingCyclesProperExchange_padicAlgCl ℓ (traitNearbyModelMap ι v hv) rfl
    (traitNearbyModelMap ι v hv).commSq_i (isPullback_traitNearbyModelMap_special ι v hv)
    (isPullback_traitNearbyModelMap_geometricGeneric ι v hv) B hB t ht

end StrictChart

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
  {κ : Type u} [Field κ] [Algebra k κ]

local notation "πF[" a "]" =>
  fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing κ)))

local notation "ιF" => endStrictRingHom κ

set_option maxHeartbeats 100000 in
set_option Elab.async false in
/-- The exchange predicate for the finite Fourier chart is the proper exchange predicate for
its arithmetic chart projection, evaluated on the strict pullback of the chart kernel. -/
theorem isFiniteFourierExchangeThird_iff (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (t : FiniteFourierExchangeThird ℓ ψ a K) :
    IsFiniteFourierExchangeThird ℓ ψ a K t ↔
      ∃ θ, IsVanishingCyclesProperExchange Λ
        (traitNearbyModelMap ιF (f₂ := f₀) πF[a] (Category.comp_id _))
        (traitNearbyModelMap ιF (f₂ := f₀) πF[a] (Category.comp_id _)).commSq_i
        (strictChartPullback Λ ιF πF[a] (finiteFourierChartKernel ℓ ψ a K))
        θ ∧ θ.hom₃ = t := by
  constructor <;> intro ht <;> exact_exchange ht

set_option maxHeartbeats 300000 in
set_option Elab.async false in
/-- A third component of a proper exchange for the finite Fourier kernel is invertible. -/
theorem isIso_of_isFiniteFourierExchangeThird (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (t : FiniteFourierExchangeThird ℓ ψ a K)
    (ht : IsFiniteFourierExchangeThird ℓ ψ a K t) : IsIso t := by
  have : IsIso (strictChartStructure ιF f₀) := isIso_strictChartStructure_id _
  revert t
  exact_exchange fun t ht => isIso_of_isProperExchangeThird_traitNearbyModelMap ℓ ιF (f₂ := f₀)
    πF[a] (Category.comp_id _) (strictChartPullback Λ ιF πF[a] (finiteFourierChartKernel ℓ ψ a K))
    (boundedConstructible_finiteFourierStrictKernel ℓ ψ a K) t ht

end Langlands.Henniart.Laumon
