import Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeComponents

/-!
# Invertibility of rational proper exchange on strict charts

The rational proper base-change isomorphisms on the first two vertices induce an
isomorphism on the cones of specialization.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]
  [IsDiscreteValuationRing (endStrictRing k)]
  {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] {ι₁ : A₁ →+* endStrictRing k}
  {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A₁)}
  {f₂ : X₂ ⟶ Spec (.of A₂)}
  [LocallyOfFiniteType (strictChartStructure ι₁ f₁)] [QuasiCompact (strictChartStructure ι₁ f₁)]
  [LocallyOfFiniteType (strictChartStructure ι₂ f₂)] [QuasiCompact (strictChartStructure ι₂ f₂)]
  {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂} [IsProper a]
  {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Check an application involving the components of a triangle in a separate declaration. -/
local elab "exact_aux " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let gt ← instantiateMVars (← g.getType)
  let v ← Term.elabTermEnsuringType e gt
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  if v.hasExprMVar then throwError "exact_aux: the term has unassigned metavariables"
  g.assign (← mkAuxTheorem gt v)
  replaceMainGoal []

set_option maxHeartbeats 1000000 in
/-- A proper exchange on strict charts induces an isomorphism on rational vanishing cycles
of a bounded constructible complex when the special and geometric generic squares are
Cartesian. -/
theorem isIso_hom₃_of_isVanishingCyclesProperExchange_padicAlgCl
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hε : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε)
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (strictChart ι₁ f₁)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι₁ f₁))))
    (hB : boundedConstructible (condensedRingObj Λ (strictChart ι₁ f₁)) B)
    {θ}
    (hθ : IsVanishingCyclesProperExchange Λ φ sq B θ) : IsIso θ.hom₃ := by
  have hθ' : IsVanishingCyclesProperExchange Λ φ hi.toCommSq B θ :=
    (congrArg (fun s => IsVanishingCyclesProperExchange Λ φ s B θ)
      (Subsingleton.elim sq hi.toCommSq)).mp hθ
  have hc := isIso_properExchange_components_padicAlgCl ℓ (φ := φ) hφ hi hε B hB
  have h := isIso_of_isVanishingCyclesProperExchange Λ φ hi.toCommSq B θ hθ'
    (by cast_proofs hc.1) (by cast_proofs hc.2)
  exact_aux h.2.2

set_option maxHeartbeats 1000000 in
/-- A map exhibited as the third component of a rational proper exchange is invertible. -/
theorem isIso_of_exists_isVanishingCyclesProperExchange_padicAlgCl
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hε : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε)
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (strictChart ι₁ f₁)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι₁ f₁))))
    (hB : boundedConstructible (condensedRingObj Λ (strictChart ι₁ f₁)) B)
    (t)
    (ht : ∃ θ, IsVanishingCyclesProperExchange Λ φ sq B θ ∧ θ.hom₃ = t) : IsIso t := by
  obtain ⟨θ, hθ, rfl⟩ := ht
  exact isIso_hom₃_of_isVanishingCyclesProperExchange_padicAlgCl ℓ φ hφ sq hi hε B hB hθ

end Langlands.Henniart.Laumon
