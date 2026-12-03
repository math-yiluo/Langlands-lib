import Langlands.Correspondence.Laumon.FourierTraitRestriction
import Langlands.Correspondence.Laumon.DerivedPullbackCoherence
import Langlands.Tactic.AbstractDefinitionalEquality

/-!
# Galois equivariance of the generic Fourier comparison at infinity

The comparison of two factorizations of a morphism commutes with automorphisms
over the two projections. Naturality allows a further comparison on the affine chart.
-/

noncomputable section

universe u vD vE uD uE

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

local notation "D(" Z ";" Λ ")" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab) (condensedRingObj Λ Z))

open Lean Meta in
private def inlineLocalLets (t : Expr) : MetaM Expr :=
  Meta.transform t (pre := fun e => do
    match e with
    | .mvar _ =>
      let e' ← instantiateMVars e
      return if e == e' then .continue else .visit e'
    | .mdata _ e => return .visit e
    | .fvar x =>
      if let some v := (← x.getDecl).value? then return .visit v
      return .continue
    | .letE _ _ value body _ => return .visit (body.instantiate1 value)
    | _ => return .continue)

/-- Pasting equivariance for two consecutive arrows gives equivariance of their composite. -/
private theorem map_comparison_equivariant {D : Type uD} [Category.{vD} D] {T : D ⥤ D}
    {A B C M : D} (i : T.obj A ⟶ B) (d : B ⟶ A) (v : A ⟶ C)
    (u : T.obj C ⟶ C) (j : T.obj M ⟶ M) (n : C ⟶ M)
    (e : A ⟶ M) (he : e = v ≫ n)
    (h : T.map v ≫ u = i ≫ d ≫ v)
    (hn : T.map n ≫ j = u ≫ n) :
    T.map e ≫ j = i ≫ d ≫ e := by
  subst e
  simp only [Functor.map_comp, Category.assoc, hn, reassoc_of% h]

open Lean in
private def categoryFromStruct (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  match e with
  | .proj ``Category 0 c => return c
  | _ =>
    if e.isAppOfArity ``Category.toCategoryStruct 2 then return e.appArg!
    throwError "expected a category structure projection ({e.ctorName}): {e}"

open Lean Meta Elab _root_.Lean.Elab.Tactic in
local elab "apply_map_comparison " hE:term ", " hV:term ", " hN:term : tactic =>
  withMainContext do
    let g ← getMainGoal
    let gt ← instantiateMVars (← g.getType)
    let some (_, lhs, rhs) := (← inlineLocalLets gt).eq? | throwError "expected an equation"
    let l := lhs.getAppArgs
    let r := rhs.getAppArgs
    let r' := r[6]!.getAppArgs
    let f := l[5]!.getAppArgs
    let #[he, hv, hn] ← #[hE, hV, hN].mapM fun stx => do
      let e ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
      | throwError "expected three proofs"
    let some (_, _, vPath) := (← inlineLocalLets (← inferType he)).eq? |
      throwError "expected a factorization"
    let some (_, vAction, _) := (← inlineLocalLets (← inferType hv)).eq? |
      throwError "expected an equivariance equation"
    let v := vPath.getAppArgs
    let D := r[0]!
    let DC ← categoryFromStruct v[1]!
    let uD ← decLevel (← getLevel D)
    let vD ← decLevel (← getLevel (← inferType f[7]!))
    let ci ← getConstInfo ``map_comparison_equivariant
    let levels := ci.levelParams.map fun lp => if lp == `uD then uD else vD
    let proof := mkAppN (mkConst ``map_comparison_equivariant levels)
      #[D, DC, f[4]!, f[5]!, r[3]!, v[3]!, f[6]!, r[5]!, r'[5]!, v[5]!, vAction.getAppArgs[6]!,
        l[6]!, v[6]!, f[7]!, he, hv, hn]
    g.assign (← Langlands.Tactic.applyWithOpaque #[``Functor.leftDerivedFunctor,
      ``AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp,
      ``leftDerivedUpperStarCompOfEq, ``pullbackSquareComparison] proof gt)
    replaceMainGoal []

private theorem comp_factor {D : Type uD} [Category.{vD} D] {x y z b : D}
    (e : x ⟶ b) (a : x ⟶ y) (d : y ⟶ z) (f : z ⟶ b) (q : x ⟶ z)
    (he : e = a ≫ d ≫ f) (h : a ≫ d = q) : e = q ≫ f :=
  he.trans ((Category.assoc a d f).symm.trans (congrArg (· ≫ f) h))

open Lean Meta Elab _root_.Lean.Elab.Tactic in
local elab "note_factor_comparison " name:ident " := " h:term ", " ha:term : tactic =>
    withMainContext do
  let g ← getMainGoal
  let h ← Term.elabTerm h none
  let ha ← Term.elabTerm ha none
  Term.synthesizeSyntheticMVarsNoPostponing
  let h ← instantiateMVars h
  let ha ← instantiateMVars ha
  let some (_, e, path) := (← inlineLocalLets (← inferType ha)).eq? |
    throwError "expected a factorization"
  let some (_, _, q) := (← inlineLocalLets (← inferType h)).eq? |
    throwError "expected a comparison"
  unless path.isAppOfArity ``CategoryStruct.comp 7 do
    throwError "expected a composite, found {path.getAppFn}"
  let a := path.getAppArgs
  unless a[6]!.isAppOfArity ``CategoryStruct.comp 7 do
    throwError "unexpected composition arguments {a[1]!.getAppFn}, {a[6]!.getAppFn}"
  let DC ← categoryFromStruct a[1]!
  let a' := a[6]!.getAppArgs
  let D := a[0]!
  let uD ← decLevel (← getLevel D)
  let vD ← decLevel (← getLevel (← inferType e))
  let ci ← getConstInfo ``comp_factor
  let levels := ci.levelParams.map fun lp => if lp == `uD then uD else vD
  let proof := mkAppN (mkConst ``comp_factor levels)
    #[D, DC, a[2]!, a[3]!, a'[3]!, a[4]!, e, a[5]!, a'[5]!, a'[6]!, q, ha, h]
  let type ← inferType proof
  let .const factorLemma _ := h.getAppFn.consumeMData | throwError "expected a comparison lemma"
  let proof ← Langlands.Tactic.applyWithOpaque #[``Functor.leftDerivedFunctor,
    ``AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp,
    ``leftDerivedUpperStarCompOfEq, ``pullbackSquareComparison,
    ``boundedConstructibleUpperStarCompatibility, ``infiniteFourierGenericRestrictionIso,
    factorLemma] proof type
  let g ← g.assert name.getId type proof
  let (_, g) ← g.intro1P
  replaceMainGoal [g]

open Lean Meta Elab _root_.Lean.Elab.Tactic in
local elab "exact_application " th:ident " [" args:term,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let gt ← instantiateMVars (← g.getType)
  let th ← realizeGlobalConstNoOverloadWithInfo th
  let args ← args.getElems.mapM fun stx => do
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let proof := mkAppN (← mkConstWithLevelParams th) args
  g.assign (← Langlands.Tactic.applyWithOpaque #[``Functor.leftDerivedFunctor,
    ``AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp,
    ``leftDerivedUpperStarCompOfEq, ``pullbackSquareComparison,
    ``boundedConstructibleUpperStarCompatibility, ``infiniteFourierGenericRestrictionIso,
    th] proof gt)
  replaceMainGoal []

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Prove the main goal with the given tactics, then replace every local definition in the
resulting proof term by its value (see `Langlands.Tactic.inlineLocalDefinitions`). -/
local elab "inline_definitions " tacs:tacticSeq : tactic => withMainContext do
  let g ← getMainGoal
  let proof ← mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
  let remaining ← Lean.Elab.Tactic.run proof.mvarId! (evalTactic tacs)
  unless remaining.isEmpty do
    throwError "unsolved goals{indentD (goalsToMessageData remaining)}"
  g.assign (← Langlands.Tactic.inlineLocalDefinitions proof)
  replaceMainGoal []

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Prove the main goal with the given tactics as a separate auxiliary theorem, with local
definitions replaced by their values, so that the kernel checks that part of the proof on its
own. -/
local elab "as_aux_theorem " tacs:tacticSeq : tactic => withMainContext do
  let g ← getMainGoal
  let proof ← mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
  let remaining ← Lean.Elab.Tactic.run proof.mvarId! (evalTactic tacs)
  unless remaining.isEmpty do
    throwError "unsolved goals{indentD (goalsToMessageData remaining)}"
  let target ← Langlands.Tactic.inlineLocalDefinitions (← g.getType)
  let value ← Langlands.Tactic.inlineLocalDefinitions proof
  let aux ← mkAuxTheorem target value (zetaDelta := true)
  g.assign (mkExpectedPropHint aux target)
  replaceMainGoal []

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Add the hypothesis `name : t` from a proof `h` of a definitionally equal proposition. The
generic restriction isomorphism at infinity is first unfolded on both sides; the remaining
conversion is checked with the derived functors and the Fourier comparison isomorphisms as
parameters. -/
local elab "note_cast " name:ident " : " t:term " := " h:term : tactic => withMainContext do
  let g ← getMainGoal
  let t ← Term.elabType t
  let h ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let t ← instantiateMVars t
  let unfold (e : Expr) : MetaM Expr := do
    deltaExpand (← Langlands.Tactic.inlineLocalDefinitions e)
      (· == ``infiniteFourierGenericRestrictionIso)
  let source ← unfold (← inferType h)
  let target ← unfold t
  let proof ← Langlands.Tactic.castWithOpaque #[``Functor.leftDerivedFunctor,
    ``AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp,
    ``leftDerivedUpperStarCompOfEq,
    ``boundedConstructibleArithmeticFourier, ``boundedConstructibleUpperStarCompatibility,
    ``extendedFourierKernelRestrictionIso] (mkExpectedPropHint (← instantiateMVars h) source)
    target
  let g ← g.assert name.getId t (mkExpectedPropHint proof
    (← Langlands.Tactic.inlineLocalDefinitions t))
  let (_, g) ← g.intro1P
  replaceMainGoal [g]

/-- Cancel the composition comparison after replacing its composite with the square
comparison by the transport-adjusted comparison. -/
private theorem cancel_comparison {D : Type*} [Category D] {x y z a b m : D}
    (A : x ⟶ y) [Epi A] (P : y ⟶ z) (D' : x ⟶ z) (U : y ⟶ a) (V : a ⟶ m)
    (W : z ⟶ b) (Z : b ⟶ m) (hs : A ≫ P = D')
    (hc : A ≫ U ≫ V = D' ≫ W ≫ Z) :
    U ≫ V = P ≫ W ≫ Z :=
  (cancel_epi A).mp (hc.trans ((congrArg (· ≫ W ≫ Z) hs.symm).trans (Category.assoc _ _ _)))

private theorem square_comp_aux {D : Type*} [Category D] {x y z : D}
    (a : x ≅ y) (b : x ≅ z) (p : y ⟶ z) (h : p ≫ b.inv = a.inv) :
    a.hom ≫ p = b.hom := by
  rw [← cancel_mono b.inv, Category.assoc, h, a.hom_inv_id, b.hom_inv_id]

/-- Composing with the square comparison gives the composition comparison transported
along the commutativity of the square. -/
private theorem comp_hom_app_squareComparison
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {T₁ T₀ X₁ X : Scheme.{u}} {c : T₁ ⟶ T₀} {p₁ : T₁ ⟶ X₁} {p₀ : T₀ ⟶ X} {q : X₁ ⟶ X}
    (w : CommSq p₁ c q p₀) (C : D(X; Λ)) :
    (leftDerivedUpperStarComp Λ c p₀).hom.app C ≫ (pullbackSquareComparison Λ w).hom.app C =
      (leftDerivedUpperStarCompOfEq Λ w.w).hom.app C := by
  exact square_comp_aux ((leftDerivedUpperStarComp Λ c p₀).app C)
    ((leftDerivedUpperStarCompOfEq Λ w.w).app C) ((pullbackSquareComparison Λ w).hom.app C)
    (pullbackSquareComparison_hom_app_comp_compOfEq_inv Λ w w.w C)

set_option maxHeartbeats 100000 in
/-- A pullback comparison is equivariant under endomorphisms of its two sources
that fix the projections. The comparison may be followed by the pullback of a
morphism on the first chart. -/
theorem pullbackSquareComparison_equivariant
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {T₁ T₀ X₁ X : Scheme.{u}} {τ : T₁ ⟶ T₁} {s : T₀ ⟶ T₀}
    {c : T₁ ⟶ T₀} {p₁ : T₁ ⟶ X₁} {p₀ : T₀ ⟶ X} {q : X₁ ⟶ X}
    (w : CommSq p₁ c q p₀) (sq : CommSq c τ s c)
    (h₁ : τ ≫ p₁ = p₁) (h₀ : s ≫ p₀ = p₀)
    (C : D(X; Λ)) {M : D(X₁; Λ)} (m : L((q)^*⟦Λ⟧).obj C ⟶ M)
    (e : L((c)^*⟦Λ⟧).obj (L((p₀)^*⟦Λ⟧).obj C) ⟶ L((p₁)^*⟦Λ⟧).obj M)
    (he : e = (pullbackSquareComparison Λ w).hom.app C ≫ L((p₁)^*⟦Λ⟧).map m) :
    L((τ)^*⟦Λ⟧).map e ≫
        (leftDerivedUpperStarCompOfEq Λ h₁).inv.app M =
      (pullbackSquareComparison Λ sq).hom.app (L((p₀)^*⟦Λ⟧).obj C) ≫
        L((c)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ h₀).inv.app C) ≫ e := by
  inline_definitions
    let B := L((p₀)^*⟦Λ⟧).obj C
    have hs := comp_hom_app_squareComparison Λ sq B
    have h := cancel_comparison
      ((leftDerivedUpperStarComp Λ τ c).hom.app B)
      ((pullbackSquareComparison Λ sq).hom.app B)
      ((leftDerivedUpperStarCompOfEq Λ sq.w).hom.app B)
      (L((τ)^*⟦Λ⟧).map ((pullbackSquareComparison Λ w).hom.app C))
      ((leftDerivedUpperStarCompOfEq Λ h₁).inv.app (L((q)^*⟦Λ⟧).obj C))
      (L((c)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ h₀).inv.app C))
      ((pullbackSquareComparison Λ w).hom.app C)
      hs (compOfEq_inputComparison Λ w w sq.w h₁ h₀ C)
    apply_map_comparison he, h, ((leftDerivedUpperStarCompOfEq Λ h₁).inv.naturality m :)

/-- The inverse composition comparison for a factorization is the usual inverse
composition comparison followed by transport along the factorization equality. -/
private theorem compOfEq_inv_app_eq
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (C : D(Z; Λ)) :
    (leftDerivedUpperStarCompOfEq Λ w).inv.app C =
      (leftDerivedUpperStarComp Λ f g).inv.app C ≫ eqToHom (by rw [w]) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- Factoring the square comparison through one common composite gives the composition
comparison for each factorization, with opposite orientations. -/
private theorem squareComparison_factor
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {T₁ T₀ X₁ X : Scheme.{u}} {c : T₁ ⟶ T₀} {p₁ : T₁ ⟶ X₁} {p₀ : T₀ ⟶ X} {q : X₁ ⟶ X}
    (w : CommSq p₁ c q p₀) (C : D(X; Λ)) :
    (leftDerivedUpperStarCompOfEq Λ w.w.symm).inv.app C ≫
        (leftDerivedUpperStarComp Λ p₁ q).hom.app C =
      (pullbackSquareComparison Λ w).hom.app C := by
  rw [compOfEq_inv_app_eq, Category.assoc, pullbackSquareComparison_hom_app]

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 100000 in
/-- The strict and affine descriptions of the geometric generic Fourier restriction
at infinity have the same arithmetic descent. -/
theorem isInfiniteFourierGenericRestrictionEquivariant (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (σ : Gal(endGenericClosure k/endField k)) :
    IsInfiniteFourierGenericRestrictionEquivariant ℓ ψ K σ := by
  inline_definitions
    unfold IsInfiniteFourierGenericRestrictionEquivariant
    intro Λ₀ b g j τ C M e sq
    let w : CommSq (infiniteFourierGenericToLine k) j (fourierDualChart k).left g :=
      ⟨infiniteFourierGenericToLine_comp k⟩
    let m := ((boundedConstructibleUpperStarCompatibility Λ ℓ (fourierDualChart k)).symm.app
        ((compactifiedArithmeticFourier ℓ ψ).obj K)) ≪≫
      (boundedConstructible _).ι.mapIso ((extendedFourierKernelRestrictionIso k ℓ ψ).app K)
    let a := (leftDerivedUpperStarCompOfEq Λ₀ w.w.symm).inv.app C
    let d := (leftDerivedUpperStarComp Λ₀ (infiniteFourierGenericToLine k) (fourierDualChart k).left).hom.app C
    let f := L((infiniteFourierGenericToLine k)^*⟦Λ₀⟧).map m.hom
    note_cast ha : e = a ≫ d ≫ f := Eq.refl e
    as_aux_theorem
      note_factor_comparison he := (squareComparison_factor Λ₀ w C), ha
      exact_application pullbackSquareComparison_equivariant [Λ₀, (inferInstance : MonObj Λ₀),
        (inferInstance : IsCommMonObj Λ₀), Spec (.of (endGenericClosure k)), endStrictTrait k,
        (fourierLine k).left, (fourierDualCompletion k).left, τ, strictTraitGalois σ, j,
        infiniteFourierGenericToLine k, g, (fourierDualChart k).left, w, sq,
        infiniteFourierGenericToLine_galois k σ, fourierStrictTargetMap_galois b σ, C, M,
        m.hom, e, he]

end Langlands.Henniart.Laumon
