import Langlands.Correspondence.Laumon.NearbyBaseLineTwistLemmas

/-!
# Twisting nearby cycles by a base complex: specialization and arithmetic action

The theorem `isNearbyBaseLineTwist` proves `IsNearbyBaseLineTwist f Λ W₀ hW B`: on a chart
`f : X ⟶ Spec (endRing k)` over the end trait, the twist
`nearbyBaseLineTwist f Λ W₀ hW B : Ψ(B ⊗ W₀|_X) ≅ Ψ(B) ⊗ Li^* W` takes the specialization map of
`B ⊗ W₀|_X` to that of `B` tensored with `Li^* W`, and the arithmetic action of every `σ` on
`Ψ(B ⊗ W₀|_X)` to the tensor product of the actions on `Ψ(B)` and on `Li^* W`.

Each square is the corresponding core lemma of `NearbyBaseLineTwistLemmas`
(`nearbyBaseLineTwist_specialization_core`, `nearbyBaseLineTwist_action_core`) applied to the
concrete functors and morphisms. The proof states the needed identities as hypotheses, replaces
the large functors, isomorphisms and morphisms of the goal and the hypotheses by variables with
`generalize_unchecked` and the local tactics below, and applies the core lemma to these
variables, so that the kernel checks the core lemma's instance with the large terms abstracted.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic in
/-- `unfold_comp_obj G` rewrites every `(F ⋙ G).obj X` in the goal to `G.obj (F.obj X)`. -/
local elab "unfold_comp_obj " g:ident : tactic => withMainContext do
  let G ← elabTerm g none
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let new ← Meta.transform tgt (post := fun e => do
    if e.isAppOfArity ``CategoryTheory.Functor.obj 6 then
      let c := e.getArg! 4
      if c.isAppOfArity ``CategoryTheory.Functor.comp 8 && c.getArg! 7 == G then
        let args := c.getAppArgs.push (e.getArg! 5)
        let pf ← mkAppOptM ``CategoryTheory.Functor.comp_obj (args.map some)
        let ty ← inferType pf
        if let some (_, _, rhs) := ty.eq? then
          return .done rhs
    return .continue)
  if new == tgt then throwError "unfold_comp_obj: no occurrence"
  replaceMainGoal [← goal.replaceTargetDefEq new]

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic in
/-- `generalize_by_arg x := e`, for a derived pullback `e = L((g)^*⟦Λ⟧)` along a morphism `g`,
replaces the main goal `G` by `∀ x, G[x]` as `generalize_unchecked x := e` does, with different
matches: a visited expression matches when it is `e`, or when it is a left derived functor (an
application with the head and number of arguments of `e`) whose underived functor (argument 12)
is a pullback along a morphism with the head constant of `g` and it is definitionally equal to
`e` at default transparency. Such a candidate that is not definitionally equal to `e` is an
error. The kernel checks the resulting proof term `m e`. -/
local elab "generalize_by_arg " x:ident " := " t:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let e ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let tgt ← instantiateMVars (← g.getType)
    let ty ← inferType e
    let key := (e.getArg! 12).appArg!.getAppFn
    let body ← withLocalDeclD x.getId ty fun v => do
      let r ← Meta.transform tgt (pre := fun s => do
        if s.toHeadIndex == e.toHeadIndex && s.headNumArgs == e.headNumArgs then
          if s == e then
            return .done v
          if (s.getArg! 12).appArg!.getAppFn == key then
            if ← isDefEq s e then
              return .done v
            else
              throwError "generalize_by_arg: candidate not defeq: {s}"
        return .continue)
      mkForallFVars #[v] r
    let m ← mkFreshExprSyntheticOpaqueMVar body (← g.getTag)
    g.assign (mkApp m e)
    replaceMainGoal [m.mvarId!]

namespace Langlands.Henniart.Laumon

section BaseLine

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

set_option maxHeartbeats 400000 in
/-- The twist of nearby cycles by the pulled-back base complex is compatible with
specialization and with the arithmetic action (`IsNearbyBaseLineTwist`). -/
theorem isNearbyBaseLineTwist (hW : IsDualizable (strictBaseLine f Λ W₀))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    IsNearbyBaseLineTwist f Λ W₀ hW B := by
  refine ⟨?_, fun σ => ?_⟩
  · have hsp := chartSpecialization_naturality Λ f (strictBaseLineTensorIso f Λ W₀ B).hom
    have hσ := chartSpecialization_eq_twistSpecializationMap Λ f (strictBaseLine f Λ W₀)
    have htm := μ_comp_chartSpecialization_tensor Λ f
      (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
    have htw : ((traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW
        (Iso.refl _) (strictChartPullback Λ (endStrictRingHom k) f B)).inv =
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).obj
          (strictChartPullback Λ (endStrictRingHom k) f B) ◁
        (traitNearbyModel (endStrictRingHom k) f).twistSpecializationMap Λ (Iso.refl _) ≫
        (traitNearbyModel (endStrictRingHom k) f).tensorMap Λ _ (strictBaseLine f Λ W₀) := rfl
    have hθ : nearbyBaseLineTwist f Λ W₀ hW B =
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).mapIso
          (strictBaseLineTensorIso f Λ W₀ B) ≪≫
        (traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW (Iso.refl _)
          (strictChartPullback Λ (endStrictRingHom k) f B) := rfl
    have hn₀ : nearbySpecialization Λ (ι := endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀) =
      chartSpecialization Λ f
        (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀)) := rfl
    have hnA : nearbySpecialization Λ (ι := endStrictRingHom k) f B =
      chartSpecialization Λ f (strictChartPullback Λ (endStrictRingHom k) f B) := rfl
    have hm := Functor.Monoidal.μIso_hom L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)
      (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
    revert hsp hσ htm htw hθ hn₀ hnA hm
    generalize_unchecked θ := nearbyBaseLineTwist f Λ W₀ hW B
    generalize_unchecked tw := (traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ
      hW (Iso.refl _) (strictChartPullback Λ (endStrictRingHom k) f B)
    generalize_unchecked n₀ :=
      nearbySpecialization Λ (ι := endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀)
    generalize_unchecked nA := nearbySpecialization Λ (ι := endStrictRingHom k) f B
    generalize_unchecked sp₀ := chartSpecialization Λ f
      (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀))
    generalize_unchecked spAW := chartSpecialization Λ f
      (strictChartPullback Λ (endStrictRingHom k) f B ⊗ strictBaseLine f Λ W₀)
    generalize_unchecked spA := chartSpecialization Λ f
      (strictChartPullback Λ (endStrictRingHom k) f B)
    generalize_unchecked spW := chartSpecialization Λ f (strictBaseLine f Λ W₀)
    generalize_unchecked σ := (traitNearbyModel (endStrictRingHom k) f).twistSpecializationMap Λ
      (Iso.refl (L(((traitNearbyModel (endStrictRingHom k) f).ε)^*⟦Λ⟧).obj
        (strictBaseLine f Λ W₀)))
    generalize_unchecked tm := (traitNearbyModel (endStrictRingHom k) f).tensorMap Λ
      (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
    generalize_unchecked e := Functor.Monoidal.μIso
      L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)
      (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
    generalize_unchecked m := Functor.LaxMonoidal.μ
      L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)
      (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
    generalize_unchecked τ := strictBaseLineTensorIso f Λ W₀ B
    dsimp only [chartNearbyCycles]
    generalize_unchecked Ψ := (traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ
    generalize_unchecked I := L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)
    exact id (fun I Ψ τ m e tm σ spW spA spAW sp₀ nA n₀ tw θ hsp hσ htm htw hθ hn₀ hnA hm =>
      nearbyBaseLineTwist_specialization_core Ψ I τ tw θ n₀ sp₀ nA spA spAW spW σ tm e m hsp hσ
        htm htw hθ hn₀ hnA hm)
  · have hexn := ((traitNearbyModelGalois f σ
        (strictRingGalois_comp_endStrictRingHom σ)).pullbackExchange Λ).naturality
        (strictBaseLineTensorIso f Λ W₀ B).hom
    have hex := (traitNearbyModelGalois f σ
        (strictRingGalois_comp_endStrictRingHom σ)).map_tensorMap_comp_pullbackExchange_app Λ
        (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
    have htmn := (traitNearbyModel (endStrictRingHom k) f).tensorMap_natural Λ
        ((leftDerivedUpperStarCompOfEq Λ
        (strictChartGalois_projection σ (strictRingGalois_comp_endStrictRingHom σ))).inv.app B)
        ((leftDerivedUpperStarCompOfEq Λ
        (strictChartGalois_projection σ (strictRingGalois_comp_endStrictRingHom σ))).inv.app
        (chartBaseLine f Λ W₀))
    have hc := map_δ_comp_δ_comp_compOfEq_inv Λ
        (strictChartGalois f σ (strictRingGalois_comp_endStrictRingHom σ))
      (strictChartProjection (endStrictRingHom k) f)
        (strictChartGalois_projection (f := f) σ (strictRingGalois_comp_endStrictRingHom σ)) B
        (chartBaseLine f Λ W₀)
    have hτ := strictBaseLineTensorIso_hom f Λ W₀ B
    have heS := Functor.Monoidal.μIso_inv
        L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧)
      (((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).obj
        (strictChartPullback Λ (endStrictRingHom k) f B))
      (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀))
    have hδn := Functor.OplaxMonoidal.δ_natural_right
        L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧)
      (((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).obj
        (strictChartPullback Λ (endStrictRingHom k) f B))
      ((traitNearbyModel (endStrictRingHom k) f).twistSpecializationMap Λ
        (Iso.refl (L(((traitNearbyModel (endStrictRingHom k) f).ε)^*⟦Λ⟧).obj
        (strictBaseLine f Λ W₀))))
    have hlib := nearbySpecialization_nearbyCyclesAction Λ f (chartBaseLine f Λ W₀) σ
        (strictRingGalois_comp_endStrictRingHom σ)
    have hnK : nearbySpecialization Λ (ι := endStrictRingHom k) f (chartBaseLine f Λ W₀) =
      chartSpecialization Λ f (strictBaseLine f Λ W₀) := rfl
    have hσ := chartSpecialization_eq_twistSpecializationMap Λ f (strictBaseLine f Λ W₀)
    have hactW := nearbyCyclesAction_eq_comp Λ f (chartBaseLine f Λ W₀) σ
      (strictRingGalois_comp_endStrictRingHom σ)
    have haW := specialFibreAction_eq_comp Λ f (chartBaseLine f Λ W₀) σ
      (strictRingGalois_comp_endStrictRingHom σ)
    have htw : ((traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW (Iso.refl _)
        (strictChartPullback Λ (endStrictRingHom k) f B)).inv =
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).obj
        (strictChartPullback Λ (endStrictRingHom k) f B) ◁
        (traitNearbyModel (endStrictRingHom k) f).twistSpecializationMap Λ (Iso.refl _) ≫
        (traitNearbyModel (endStrictRingHom k) f).tensorMap Λ _ (strictBaseLine f Λ W₀) := rfl
    have hθ : nearbyBaseLineTwist f Λ W₀ hW B =
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).mapIso
        (strictBaseLineTensorIso f Λ W₀ B) ≪≫
        (traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW (Iso.refl _)
          (strictChartPullback Λ (endStrictRingHom k) f B) := rfl
    have haA := nearbyCyclesAction_eq_comp Λ f B σ (strictRingGalois_comp_endStrictRingHom σ)
    have haY := nearbyCyclesAction_eq_comp Λ f (B ⊗ chartBaseLine f Λ W₀) σ
      (strictRingGalois_comp_endStrictRingHom σ)
    revert hexn hex htmn hc hτ heS hδn hlib hnK hσ hactW haW htw hθ haA haY
    generalize_unchecked θ := nearbyBaseLineTwist f Λ W₀ hW B
    generalize_unchecked tw := (traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW
        (Iso.refl _) (strictChartPullback Λ (endStrictRingHom k) f B)
    generalize_unchecked aY := nearbyCyclesAction Λ f (B ⊗ (chartBaseLine f Λ W₀)) σ
        (strictRingGalois_comp_endStrictRingHom σ)
    generalize_unchecked aA := nearbyCyclesAction Λ f B σ (strictRingGalois_comp_endStrictRingHom σ)
    generalize_unchecked aW := specialFibreAction Λ f (chartBaseLine f Λ W₀) σ
        (strictRingGalois_comp_endStrictRingHom σ)
    generalize_unchecked actW := nearbyCyclesAction Λ f (chartBaseLine f Λ W₀) σ
        (strictRingGalois_comp_endStrictRingHom σ)
    generalize_unchecked ψ := pullbackSquareComparison Λ
        (traitNearbyModelGalois f σ (strictRingGalois_comp_endStrictRingHom σ)).commSq_i
    refine id (fun ψ => ?_)
    generalize_unchecked q := ψ.hom.app (strictBaseLine f Λ W₀)
    generalize_unchecked nK := nearbySpecialization Λ (ι := endStrictRingHom k) f
        (chartBaseLine f Λ W₀)
    generalize_unchecked spW := chartSpecialization Λ f (strictBaseLine f Λ W₀)
    generalize_unchecked tsp := (traitNearbyModel (endStrictRingHom k) f).twistSpecializationMap Λ
        (Iso.refl (L(((traitNearbyModel (endStrictRingHom k) f).ε)^*⟦Λ⟧).obj
        (strictBaseLine f Λ W₀)))
    generalize_unchecked cAW :=
        (leftDerivedUpperStarCompOfEq Λ
        (strictChartGalois_projection σ (strictRingGalois_comp_endStrictRingHom σ))).inv.app B ⊗ₘ
        (leftDerivedUpperStarCompOfEq Λ
        (strictChartGalois_projection σ (strictRingGalois_comp_endStrictRingHom σ))).inv.app
        (chartBaseLine f Λ W₀)
    generalize_unchecked cY :=
        (leftDerivedUpperStarCompOfEq Λ
        (strictChartGalois_projection σ (strictRingGalois_comp_endStrictRingHom σ))).inv.app
        (B ⊗ (chartBaseLine f Λ W₀))
    generalize_unchecked cA :=
        (leftDerivedUpperStarCompOfEq Λ
        (strictChartGalois_projection σ (strictRingGalois_comp_endStrictRingHom σ))).inv.app B
    generalize_unchecked cW :=
        (leftDerivedUpperStarCompOfEq Λ
        (strictChartGalois_projection σ (strictRingGalois_comp_endStrictRingHom σ))).inv.app
        (chartBaseLine f Λ W₀)
    generalize_unchecked eS := Functor.Monoidal.μIso
        L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧)
        (((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).obj
        (strictChartPullback Λ (endStrictRingHom k) f B))
        (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀))
    generalize_unchecked dS' := Functor.OplaxMonoidal.δ
        L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧)
        (((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).obj
        (strictChartPullback Λ (endStrictRingHom k) f B))
        (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀))
    generalize_unchecked dS := Functor.OplaxMonoidal.δ
        L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧)
        (((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).obj
        (strictChartPullback Λ (endStrictRingHom k) f B))
        (((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).obj (strictBaseLine f Λ W₀))
    generalize_unchecked dP := Functor.OplaxMonoidal.δ
        L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧) B (chartBaseLine f Λ W₀)
    generalize_unchecked δG := Functor.OplaxMonoidal.δ
        L((strictChartGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧)
        (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
    generalize_unchecked tm := (traitNearbyModel (endStrictRingHom k) f).tensorMap Λ
        (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
    generalize_unchecked ex :=
        (traitNearbyModelGalois f σ (strictRingGalois_comp_endStrictRingHom σ)).pullbackExchange Λ
    generalize_unchecked τ := strictBaseLineTensorIso f Λ W₀ B
    dsimp only [chartNearbyCycles, traitNearbyModelGalois]
    generalize_by_arg G :=
        L((strictChartGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧)
    refine id (fun G => ?_)
    unfold_comp_obj G
    generalize_unchecked tmG := (traitNearbyModel (endStrictRingHom k) f).tensorMap Λ
        (G.obj (strictChartPullback Λ (endStrictRingHom k) f B)) (G.obj (strictBaseLine f Λ W₀))
    generalize_unchecked Ψ := ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ)
    generalize_unchecked I := L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)
    generalize_unchecked S :=
        L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧)
    exact id (fun S I Ψ tmG τ ex tm δG dP dS dS' eS cW cA cY cAW tsp spW nK q actW aW aA aY tw θ
        hexn hex htmn hc hτ heS hδn hlib hnK hσ hactW haW htw hθ haA haY =>
      nearbyBaseLineTwist_action_core Ψ I G S τ tw θ ex tm tmG δG cAW dP dS eS cY cA cW tsp nK
        spW q actW aW aA aY hexn hex htmn hc hτ dS' heS hδn hlib hnK hσ hactW haW htw hθ haA haY)

end BaseLine

end Langlands.Henniart.Laumon
