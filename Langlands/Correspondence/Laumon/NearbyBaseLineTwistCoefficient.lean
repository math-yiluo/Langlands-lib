import Langlands.Correspondence.Laumon.NearbyBaseLineTwistLemmas

/-!
# Twisting nearby cycles by a base complex: coefficient change

The theorem `isNearbyBaseLineTwistCoefficient` proves
`IsNearbyBaseLineTwistCoefficient f a W₀ hW hW' B`: for a morphism `a : Λ ⟶ Λ'` of commutative
condensed rings with derived extension of scalars `T_a`, the twists of nearby cycles for
`(B, W₀)` and for `(T_a B, T_a W₀)` correspond under the coefficient comparisons of nearby
cycles, `specialBaseLineCoefficientIso` and `baseLineInputCoefficientIso`.

The square is `nearbyBaseLineTwist_coefficient_core` of `NearbyBaseLineTwistLemmas` applied to
the concrete functors and morphisms, by the same method as in `NearbyBaseLineTwistSquares`: the
proof states the needed identities as hypotheses, replaces the large terms of the goal and of the
hypotheses by variables, and applies the core lemma to the variables. The local tactic
`replace_term` identifies the two spellings of the extension of scalars on the strict chart (as
the total space of the trait model and as `strictChart`), and `unfold_all_comp_obj` unfolds the
objects of composite functors.

The weil-conjectures lemmas used here and the definitions of the statement name the monoidal
structures of the derived categories by different instance terms, which agree only after
unfolding. Where a hypothesis meets the corresponding hypothesis of the core lemma, the local
tactics `exact_unchecked` and `rfl_unchecked` close the goal without the elaborator's comparison
of the two types; the kernel compares them when it checks the proof term.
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
/-- `replace_term e₁ => e₂` replaces every visited expression of the goal that is `e₁`, or has
the head and arity of `e₁` and is definitionally equal to it at instances transparency, by `e₂`.
The new goal is checked against the old one only by the kernel. -/
local elab "replace_term " t₁:term " => " t₂:term : tactic => withMainContext do
  let e₁ ← Term.elabTerm t₁ none
  let e₂ ← Term.elabTerm t₂ none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e₁ ← instantiateMVars e₁
  let e₂ ← instantiateMVars e₂
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let count ← IO.mkRef (0 : Nat)
  let new ← Meta.transform tgt (pre := fun s => do
    if s.toHeadIndex == e₁.toHeadIndex && s.headNumArgs == e₁.headNumArgs then
      if s == e₁ then
        count.modify (· + 1)
        return .done e₂
      if ← withTransparency .instances (isDefEq s e₁) then
        count.modify (· + 1)
        return .done e₂
    return .continue)
  if (← count.get) == 0 then throwError "replace_term: no occurrence"
  replaceMainGoal [← g.replaceTargetDefEq new]

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic in
/-- `unfold_all_comp_obj` rewrites every `(F ⋙ G).obj X` in the goal to `G.obj (F.obj X)`. -/
local elab "unfold_all_comp_obj" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let count ← IO.mkRef (0 : Nat)
  let new ← Meta.transform tgt (post := fun e => do
    if e.isAppOfArity ``CategoryTheory.Functor.obj 6 then
      let c := e.getArg! 4
      if c.isAppOfArity ``CategoryTheory.Functor.comp 8 then
        let args := c.getAppArgs.push (e.getArg! 5)
        let pf ← mkAppOptM ``CategoryTheory.Functor.comp_obj (args.map some)
        let ty ← inferType pf
        if let some (_, _, rhs) := ty.eq? then
          count.modify (· + 1)
          return .done rhs
    return .continue)
  if (← count.get) == 0 then throwError "unfold_all_comp_obj: no occurrence"
  replaceMainGoal [← goal.replaceTargetDefEq new]

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic in
/-- `id_wrap` replaces the main goal `G`, which must be a proposition, by a new goal `G` and
closes the old goal with `@id G p` for the proof `p` of the new goal, without inferring the type
of `G`. The `id` keeps an application `p e` of a later λ-abstraction `p` in the final term, where
`instantiateMVars` would otherwise β-reduce it. -/
local elab "id_wrap" : tactic => do
  let g ← getMainGoal
  let G ← instantiateMVars (← g.getType)
  let m ← mkFreshExprSyntheticOpaqueMVar G (← g.getTag)
  g.assign (mkApp2 (mkConst ``id [Level.zero]) G m)
  replaceMainGoal [m.mvarId!]

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic in
/-- `exact_unchecked e` closes the main goal with the term `e`, elaborated without expected type.
The elaborator does not compare the type of `e` with the goal; the kernel checks the final proof
term, so a term whose type is not definitionally equal to the goal makes the declaration fail in
the kernel. -/
local elab "exact_unchecked " t:term : tactic => withMainContext do
  let g ← getMainGoal
  let v ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  if v.hasExprMVar then throwError "exact_unchecked: the term has unassigned metavariables"
  g.assign v
  replaceMainGoal []

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic in
/-- `rfl_unchecked` closes a main goal `@Eq α a b` with `@Eq.refl α a`. The elaborator does not
check that `a` and `b` are definitionally equal; the kernel checks the final proof term. -/
local elab "rfl_unchecked" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let .app (.app (.app (.const ``Eq [lvl]) α) lhs) _ := tgt
    | throwError "rfl_unchecked: the goal is not an equation"
  g.assign (mkApp2 (mkConst ``Eq.refl [lvl]) α lhs)
  replaceMainGoal []

namespace Langlands.Henniart.Laumon

section Coefficients

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

set_option maxHeartbeats 800000 in
/-- The twists of nearby cycles by the pulled-back base complex commute with the coefficient
change `T_a` (`IsNearbyBaseLineTwistCoefficient`). -/
theorem isNearbyBaseLineTwistCoefficient (hW : IsDualizable (strictBaseLine f Λ W₀))
    (hW' : IsDualizable (strictBaseLine f Λ' (baseLineCoefficientChange a W₀)))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    IsNearbyBaseLineTwistCoefficient f a W₀ hW hW' B := by
  delta IsNearbyBaseLineTwistCoefficient
  have hθ : nearbyBaseLineTwist f Λ W₀ hW B =
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).mapIso
          (strictBaseLineTensorIso f Λ W₀ B) ≪≫
        (traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW (Iso.refl _)
          (strictChartPullback Λ (endStrictRingHom k) f B) := rfl
  have hθ' : nearbyBaseLineTwist f Λ' (baseLineCoefficientChange a W₀) hW'
        ((L(Mod.extendScalars (coefficientMap a X))).obj B) =
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ').mapIso
          (strictBaseLineTensorIso f Λ' (baseLineCoefficientChange a W₀)
            ((L(Mod.extendScalars (coefficientMap a X))).obj B)) ≪≫
        (traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ' hW' (Iso.refl _)
          (strictChartPullback Λ' (endStrictRingHom k) f
            ((L(Mod.extendScalars (coefficientMap a X))).obj B)) := rfl
  have htw : ((traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW (Iso.refl _)
        (strictChartPullback Λ (endStrictRingHom k) f B)).inv =
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).obj
          (strictChartPullback Λ (endStrictRingHom k) f B) ◁
        (traitNearbyModel (endStrictRingHom k) f).twistSpecializationMap Λ (Iso.refl _) ≫
        (traitNearbyModel (endStrictRingHom k) f).tensorMap Λ _ (strictBaseLine f Λ W₀) := by
    rfl_unchecked
  have htw' : ((traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ' hW'
        (Iso.refl _) (strictChartPullback Λ' (endStrictRingHom k) f
          ((L(Mod.extendScalars (coefficientMap a X))).obj B))).inv =
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ').obj
          (strictChartPullback Λ' (endStrictRingHom k) f
            ((L(Mod.extendScalars (coefficientMap a X))).obj B)) ◁
        (traitNearbyModel (endStrictRingHom k) f).twistSpecializationMap Λ' (Iso.refl _) ≫
        (traitNearbyModel (endStrictRingHom k) f).tensorMap Λ' _
          (strictBaseLine f Λ' (baseLineCoefficientChange a W₀)) := by
    rfl_unchecked
  have hσ := chartSpecialization_eq_twistSpecializationMap Λ f (strictBaseLine f Λ W₀)
  have hσ' := chartSpecialization_eq_twistSpecializationMap Λ' f
    (strictBaseLine f Λ' (baseLineCoefficientChange a W₀))
  have hncmB := nearbyCyclesCoefficientMap.eq_1 (ι := endStrictRingHom k) a f B
  have hncmY := nearbyCyclesCoefficientMap.eq_1 (ι := endStrictRingHom k) a f
    (B ⊗ chartBaseLine f Λ W₀)
  have hsbci : specialBaseLineCoefficientIso f a W₀ =
      (derivedUpperStarExtendScalarsIso a (traitNearbyModel (endStrictRingHom k) f).i).app
          (strictBaseLine f Λ W₀) ≪≫
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ'⟧).mapIso
          (strictBaseLineCoefficientIso f a W₀) := rfl
  have hbici : baseLineInputCoefficientIso f a W₀ B =
      ((derivedExtendScalarsTensorIso a X).app B).app (chartBaseLine f Λ W₀) ≪≫
        whiskerLeftIso _ (chartBaseLineCoefficientIso f a W₀) := rfl
  have hsbli : strictBaseLineCoefficientIso f a W₀ =
      (derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).app
          (chartBaseLine f Λ W₀) ≪≫
        L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).mapIso
          (chartBaseLineCoefficientIso f a W₀) := rfl
  have hτ := strictBaseLineTensorIso_hom f Λ W₀ B
  have hτ' := strictBaseLineTensorIso_hom f Λ' (baseLineCoefficientChange a W₀)
    ((L(Mod.extendScalars (coefficientMap a X))).obj B)
  have hcm := chartNearbyCyclesCoefficientMap_naturality a f
    (strictBaseLineTensorIso f Λ W₀ B).hom
  have hkun := (traitNearbyModel (endStrictRingHom k) f).extendScalars_map_tensorMap a
    (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
  have hΦAW := extendScalarsComparison_traitNearbyModel a f
    (strictChartPullback Λ (endStrictRingHom k) f B ⊗ strictBaseLine f Λ W₀)
  have hΦA := extendScalarsComparison_traitNearbyModel a f
    (strictChartPullback Λ (endStrictRingHom k) f B)
  have hΦW := extendScalarsComparison_traitNearbyModel a f (strictBaseLine f Λ W₀)
  have hmS := derivedExtendScalarsTensorIso_natural a
    (strictChartSpecial (endStrictRingHom k) f)
    (𝟙 (((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).obj
      (strictChartPullback Λ (endStrictRingHom k) f B)))
    ((traitNearbyModel (endStrictRingHom k) f).twistSpecializationMap Λ
      (Iso.refl (L(((traitNearbyModel (endStrictRingHom k) f).ε)^*⟦Λ⟧).obj
        (strictBaseLine f Λ W₀))))
  have htm' := (traitNearbyModel (endStrictRingHom k) f).tensorMap_natural Λ'
    ((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app B)
    (strictBaseLineCoefficientIso f a W₀).hom
  have hsp' := chartSpecialization_naturality Λ' f (strictBaseLineCoefficientIso f a W₀).hom
  have hspc := chartSpecialization_extendScalars f a (strictBaseLine f Λ W₀)
  have hPμ := extendScalars_tensorHom_comp_μ_leftDerivedUpperStar a
    (strictChartProjection (endStrictRingHom k) f) B (chartBaseLine f Λ W₀)
  have hδμP := Functor.Monoidal.δ_μ L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧) B
    (chartBaseLine f Λ W₀)
  have hμδP' := Functor.Monoidal.μ_δ L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧)
    ((L(Mod.extendScalars (coefficientMap a X))).obj B)
    ((L(Mod.extendScalars (coefficientMap a X))).obj (chartBaseLine f Λ W₀))
  have hδn' := Functor.OplaxMonoidal.δ_natural_right
    L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧)
    ((L(Mod.extendScalars (coefficientMap a X))).obj B) (chartBaseLineCoefficientIso f a W₀).hom
  revert hθ hθ' htw htw' hσ hσ' hncmB hncmY hsbci hbici hsbli hτ hτ' hcm hkun hΦAW hΦA hΦW hmS
    htm' hsp' hspc hPμ hδμP hμδP' hδn'
  generalize_unchecked θ := nearbyBaseLineTwist f Λ W₀ hW B
  generalize_unchecked θ' := nearbyBaseLineTwist f Λ' (baseLineCoefficientChange a W₀) hW'
    ((L(Mod.extendScalars (coefficientMap a X))).obj B)
  generalize_unchecked tw := (traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW
    (Iso.refl _) (strictChartPullback Λ (endStrictRingHom k) f B)
  generalize_unchecked tw' := (traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ'
    hW' (Iso.refl _) (strictChartPullback Λ' (endStrictRingHom k) f
      ((L(Mod.extendScalars (coefficientMap a X))).obj B))
  generalize_unchecked ncmY := nearbyCyclesCoefficientMap (ι := endStrictRingHom k) a f
    (B ⊗ chartBaseLine f Λ W₀)
  generalize_unchecked ncmB := nearbyCyclesCoefficientMap (ι := endStrictRingHom k) a f B
  generalize_unchecked sbci := specialBaseLineCoefficientIso f a W₀
  generalize_unchecked bici := baseLineInputCoefficientIso f a W₀ B
  generalize_unchecked sbli := strictBaseLineCoefficientIso f a W₀
  generalize_unchecked ζ := chartBaseLineCoefficientIso f a W₀
  generalize_unchecked τ := strictBaseLineTensorIso f Λ W₀ B
  generalize_unchecked τ' := strictBaseLineTensorIso f Λ' (baseLineCoefficientChange a W₀)
    ((L(Mod.extendScalars (coefficientMap a X))).obj B)
  generalize_unchecked ψS := derivedExtendScalarsTensorIso a
    (strictChartSpecial (endStrictRingHom k) f)
  generalize_unchecked ψC := derivedExtendScalarsTensorIso a (strictChart (endStrictRingHom k) f)
  generalize_unchecked ψX := derivedExtendScalarsTensorIso a X
  generalize_unchecked Pp := derivedUpperStarExtendScalarsIso a
    (strictChartProjection (endStrictRingHom k) f)
  generalize_unchecked Pi := derivedUpperStarExtendScalarsIso a
    (traitNearbyModel (endStrictRingHom k) f).i
  id_wrap
  intro Pi Pp ψX ψC ψS τ' τ ζ sbli bici sbci ncmB ncmY tw' tw θ' θ hθ hθ' htw htw' hσ hσ' hncmB
    hncmY hsbci hbici hsbli hτ hτ' hcm hkun hΦAW hΦA hΦW hmS htm' hsp' hspc hPμ hδμP hμδP' hδn'
  have hsbci' : sbci.hom = Pi.hom.app (strictBaseLine f Λ W₀) ≫
      L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ'⟧).map sbli.hom :=
    by exact_unchecked congrArg Iso.hom hsbci
  have hbici' : bici.hom = (ψX.hom.app B).app (chartBaseLine f Λ W₀) ≫
      (L(Mod.extendScalars (coefficientMap a X))).obj B ◁ ζ.hom :=
    by exact_unchecked congrArg Iso.hom hbici
  have hsbli' : sbli.hom = Pp.hom.app (chartBaseLine f Λ W₀) ≫
      L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map ζ.hom := by
    exact_unchecked congrArg Iso.hom hsbli
  have hpp := tensorHom_eq_tensorHom_comp_of_whiskerLeft_aux (Pp.hom.app B)
    (Pp.hom.app (chartBaseLine f Λ W₀))
    (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map ζ.hom) sbli.hom
    (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).obj
        ((L(Mod.extendScalars (coefficientMap a X))).obj B) ◁
      L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map ζ.hom)
    hsbli' rfl
  clear hsbci hbici hsbli hsbli'
  revert hθ hθ' htw htw' hσ hσ' hncmB hncmY hτ hτ' hcm hkun hΦAW hΦA hΦW hmS htm' hsp' hspc
    hPμ hδμP hμδP' hδn' hsbci' hbici' hpp
  dsimp only [chartNearbyCycles]
  generalize_unchecked mS := (ψS.hom.app (((traitNearbyModel (endStrictRingHom k) f).nearbyCycles
    Λ).obj (strictChartPullback Λ (endStrictRingHom k) f B))).app
      (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀))
  generalize_unchecked mS₂ := (ψS.hom.app (((traitNearbyModel (endStrictRingHom k) f).nearbyCycles
    Λ).obj (strictChartPullback Λ (endStrictRingHom k) f B))).app
      (((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).obj (strictBaseLine f Λ W₀))
  generalize_unchecked mx := (ψC.hom.app (strictChartPullback Λ (endStrictRingHom k) f B)).app
    (strictBaseLine f Λ W₀)
  generalize_unchecked mX := (ψX.hom.app B).app (chartBaseLine f Λ W₀)
  generalize_unchecked ppS := Pp.hom.app B ⊗ₘ sbli.hom
  generalize_unchecked ppK := Pp.hom.app B ⊗ₘ Pp.hom.app (chartBaseLine f Λ W₀)
  generalize_unchecked PpB := Pp.hom.app B
  generalize_unchecked PpY := Pp.hom.app (B ⊗ chartBaseLine f Λ W₀)
  generalize_unchecked PiW := Pi.hom.app (strictBaseLine f Λ W₀)
  generalize_unchecked wζ := (L(Mod.extendScalars (coefficientMap a X))).obj B ◁ ζ.hom
  generalize_unchecked wPζ := L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).obj
      ((L(Mod.extendScalars (coefficientMap a X))).obj B) ◁
    L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map ζ.hom
  revert Pi Pp ψX ψC ψS τ' τ ζ sbli bici sbci ncmB ncmY tw' tw θ' θ
  dsimp only [chartNearbyCycles]
  replace_term L(Mod.extendScalars
      (coefficientMap a (traitNearbyModel (endStrictRingHom k) f).total)) =>
    L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))
  unfold_all_comp_obj
  generalize_unchecked cmAW := chartNearbyCyclesCoefficientMap f a
    (strictChartPullback Λ (endStrictRingHom k) f B ⊗ strictBaseLine f Λ W₀)
  generalize_unchecked cmY := chartNearbyCyclesCoefficientMap f a
    (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀))
  generalize_unchecked cmA := chartNearbyCyclesCoefficientMap f a
    (strictChartPullback Λ (endStrictRingHom k) f B)
  generalize_unchecked cmW := chartNearbyCyclesCoefficientMap f a (strictBaseLine f Λ W₀)
  generalize_unchecked ΦAW := (traitNearbyModel (endStrictRingHom k) f).extendScalarsComparison a
    (strictChartPullback Λ (endStrictRingHom k) f B ⊗ strictBaseLine f Λ W₀)
  generalize_unchecked ΦA := (traitNearbyModel (endStrictRingHom k) f).extendScalarsComparison a
    (strictChartPullback Λ (endStrictRingHom k) f B)
  generalize_unchecked ΦW := (traitNearbyModel (endStrictRingHom k) f).extendScalarsComparison a
    (strictBaseLine f Λ W₀)
  generalize_unchecked spW := chartSpecialization Λ f (strictBaseLine f Λ W₀)
  generalize_unchecked spW' := chartSpecialization Λ' f
    (strictBaseLine f Λ' (baseLineCoefficientChange a W₀))
  generalize_unchecked spTW := chartSpecialization Λ' f
    ((L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))).obj
      (strictBaseLine f Λ W₀))
  generalize_unchecked tsp := (traitNearbyModel (endStrictRingHom k) f).twistSpecializationMap Λ
    (Iso.refl (L(((traitNearbyModel (endStrictRingHom k) f).ε)^*⟦Λ⟧).obj
      (strictBaseLine f Λ W₀)))
  generalize_unchecked tsp' := (traitNearbyModel (endStrictRingHom k) f).twistSpecializationMap
    Λ' (Iso.refl (L(((traitNearbyModel (endStrictRingHom k) f).ε)^*⟦Λ'⟧).obj
      (strictBaseLine f Λ' (baseLineCoefficientChange a W₀))))
  generalize_unchecked tm := (traitNearbyModel (endStrictRingHom k) f).tensorMap Λ
    (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
  generalize_unchecked tm' := (traitNearbyModel (endStrictRingHom k) f).tensorMap Λ'
    (strictChartPullback Λ' (endStrictRingHom k) f
      ((L(Mod.extendScalars (coefficientMap a X))).obj B))
    (strictBaseLine f Λ' (baseLineCoefficientChange a W₀))
  generalize_unchecked tmT := (traitNearbyModel (endStrictRingHom k) f).tensorMap Λ'
    ((L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))).obj
      (strictChartPullback Λ (endStrictRingHom k) f B))
    ((L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))).obj
      (strictBaseLine f Λ W₀))
  generalize_unchecked μP' := Functor.LaxMonoidal.μ
    L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧)
    ((L(Mod.extendScalars (coefficientMap a X))).obj B)
    ((L(Mod.extendScalars (coefficientMap a X))).obj (chartBaseLine f Λ W₀))
  generalize_unchecked δP'₂ := Functor.OplaxMonoidal.δ
    L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧)
    ((L(Mod.extendScalars (coefficientMap a X))).obj B)
    ((L(Mod.extendScalars (coefficientMap a X))).obj (chartBaseLine f Λ W₀))
  generalize_unchecked δP'₁ := Functor.OplaxMonoidal.δ
    L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧)
    ((L(Mod.extendScalars (coefficientMap a X))).obj B)
    (chartBaseLine f Λ' (baseLineCoefficientChange a W₀))
  generalize_unchecked δP := Functor.OplaxMonoidal.δ
    L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧) B (chartBaseLine f Λ W₀)
  generalize_unchecked μP := Functor.LaxMonoidal.μ
    L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧) B (chartBaseLine f Λ W₀)
  generalize_unchecked Ψ := (traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ
  generalize_unchecked Ψ' := (traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ'
  generalize_unchecked I := L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)
  generalize_unchecked I' := L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ'⟧)
  generalize_unchecked TS := L(Mod.extendScalars
    (coefficientMap a (strictChartSpecial (endStrictRingHom k) f)))
  generalize_unchecked Tx := L(Mod.extendScalars
    (coefficientMap a (strictChart (endStrictRingHom k) f)))
  id_wrap
  intro Tx TS I' I Ψ' Ψ μP δP δP'₁ δP'₂ μP' tmT tm' tm tsp' tsp spTW spW' spW
    ΦW ΦA ΦAW cmW cmA cmY cmAW Pi Pp ψX ψC ψS τ' τ ζ sbli bici sbci ncmB ncmY tw' tw θ' θ
    wPζ wζ PiW PpY PpB ppK ppS mX mx mS₂ mS hθ hθ' htw htw' hσ hσ' hncmB hncmY hτ hτ' hcm hkun
    hΦAW hΦA hΦW hmS htm' hsp' hspc hPμ hδμP hμδP' hδn' hsbci hbici hpp
  refine nearbyBaseLineTwist_coefficient_core Ψ I Ψ' I' TS Tx
      L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧) τ tw θ τ' tw' θ' tsp spW tm tsp'
      spW' tm' mS mS₂ ncmB cmA PpB ncmY cmY PpY sbci PiW sbli.hom bici.hom mX wζ cmAW cmW ΦAW ΦA
      ΦW mx tmT ppS ppK wPζ μP' δP'₂ δP'₁ δP μP spTW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  exact_unchecked hθ
  exact_unchecked hθ'
  exact_unchecked htw
  exact_unchecked htw'
  exact_unchecked hσ
  exact_unchecked hσ'
  exact_unchecked hncmB
  exact_unchecked hncmY
  exact_unchecked hsbci
  exact_unchecked hbici
  exact_unchecked hτ
  exact_unchecked hτ'
  exact_unchecked hcm
  exact_unchecked hkun
  exact_unchecked hΦAW
  exact_unchecked hΦA
  exact_unchecked hΦW
  exact_unchecked hmS
  exact_unchecked htm'
  exact_unchecked hsp'
  exact_unchecked hspc
  exact_unchecked hPμ
  exact_unchecked hδμP
  exact_unchecked hμδP'
  exact_unchecked hδn'.symm
  exact_unchecked hpp

end Coefficients

end Langlands.Henniart.Laumon
