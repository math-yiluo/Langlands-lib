import Langlands.Correspondence.Laumon.SelfModelBaseChange
import Langlands.Correspondence.Laumon.DerivedPullbackCoherence
import Langlands.Tactic.AbstractDefinitionalEquality

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

universe v₁ v₂ u₁ u₂ in
/-- The component `α.app X`, as a definition that is not a structure projection. The kernel
compares two applications of a definition argument by argument, while it unfolds a projection
such as `NatTrans.app` and reduces the projected structure before comparing its arguments; for the
terms below, whose implicit arguments agree only up to unfolding of instances, the latter is too
expensive. -/
private def appR {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}
    (α : F ⟶ G) (X : C) : F.obj X ⟶ G.obj X :=
  α.app X

universe v u₁ in
/-- The composite `f ≫ g`, as a definition that is not a structure projection (see `appR`). -/
private def compR {C : Type u₁} [CategoryStruct.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z :=
  f ≫ g

universe v₁ v₂ u₁ u₂ in
/-- The image `F.map f`, as a definition that is not a structure projection (see `appR`). -/
private def mapR {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
    {X Y : C} (f : X ⟶ Y) : F.obj X ⟶ F.obj Y :=
  F.map f

universe v₁ v₂ u₁ u₂ in
/-- The value `F.obj X`, as a definition that is not a structure projection (see `appR`). -/
private def objR {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
    (X : C) : D :=
  F.obj X

universe v u₁ in
/-- The type of arrows `X ⟶ Y`, as a definition that is not a structure projection. -/
private def homR {C : Type u₁} [Quiver.{v} C] (X Y : C) : Type v := X ⟶ Y

universe v u₁ in
private def isoHomR {C : Type u₁} [Category.{v} C] {X Y : C} (i : X ≅ Y) : X ⟶ Y :=
  i.hom

universe v u₁ in
private def isoInvR {C : Type u₁} [Category.{v} C] {X Y : C} (i : X ≅ Y) : Y ⟶ X :=
  i.inv

open Lean Meta in
/-- Express the category operations in `e` with regular definitions so that the kernel can
compare their arguments before reducing the constructions behind the operations. -/
private def regularize (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    if x.isAppOfArity ``NatTrans.app 8 then
      return .done (mkAppN (mkConst ``appR x.getAppFn.constLevels!) x.getAppArgs)
    if x.isAppOfArity ``Quiver.Hom 4 then
      return .done (mkAppN (mkConst ``homR x.getAppFn.constLevels!) x.getAppArgs)
    if x.isAppOfArity ``Functor.obj 6 then
      return .done (mkAppN (mkConst ``objR x.getAppFn.constLevels!) x.getAppArgs)
    if x.isAppOfArity ``Functor.map 8 then
      return .done (mkAppN (mkConst ``mapR x.getAppFn.constLevels!) x.getAppArgs)
    if x.isAppOfArity ``Iso.hom 5 then
      return .done (mkAppN (mkConst ``isoHomR x.getAppFn.constLevels!) x.getAppArgs)
    if x.isAppOfArity ``Iso.inv 5 then
      return .done (mkAppN (mkConst ``isoInvR x.getAppFn.constLevels!) x.getAppArgs)
    if x.isAppOfArity ``CategoryStruct.comp 7 then
      return .done (mkAppN (mkConst ``compR x.getAppFn.constLevels!) x.getAppArgs)
    return .done x)

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Close the goal with the term `e`, elaborated without the goal as expected type; the kernel
checks it against the goal. -/
local elab "exact_unchecked " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let gt ← instantiateMVars (← g.getType)
  let v ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  if v.hasMVar then throwError "exact_unchecked: the term has unassigned metavariables"
  let t ← instantiateMVars (← inferType v)
  let t' ← regularize t
  let gt' ← regularize gt
  g.assign (← mkExpectedTypeHint (← mkExpectedTypeHint (← mkExpectedTypeHint v t') gt') gt)
  replaceMainGoal []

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

open Lean in
private def projectionWrapper? (name : Name) : Option Name :=
  if name == ``NatTrans.app then some ``appR
  else if name == ``Quiver.Hom then some ``homR
  else if name == ``Functor.obj then some ``objR
  else if name == ``Functor.map then some ``mapR
  else if name == ``Iso.hom then some ``isoHomR
  else if name == ``Iso.inv then some ``isoInvR
  else if name == ``CategoryStruct.comp then some ``compR
  else none

open Lean in
/-- Wrap the outermost differing projection applications consistently in both types. -/
private partial def wrapAtDifference (a b : Expr) : Expr × Expr := Id.run do
  if a == b then return (a, b)
  let af := a.getAppFn
  let bf := b.getAppFn
  let aa := a.getAppArgs
  let ba := b.getAppArgs
  if af == bf && aa.size == ba.size && !aa.isEmpty then
    if let .const name levels := af then
      if let some wrapper := projectionWrapper? name then
        return (mkAppN (mkConst wrapper levels) aa, mkAppN (mkConst wrapper levels) ba)
    let (aArgs, bArgs) := (aa.zipWith wrapAtDifference ba).unzip
    return (mkAppN af aArgs, mkAppN bf bArgs)
  return (a, b)

open Lean Meta in
/-- Expose each projection outside an argument comparison from the outside in. Consecutive
ascriptions differ by unfolding a single layer, keeping the unchanged arguments available
for syntactic comparison. -/
private def alignProof (proof goal : Expr) : MetaM Expr := do
  let ty ← inlineLocalLets (← instantiateMVars (← inferType proof))
  let gt ← inlineLocalLets goal
  let mut a := ty
  let mut b := gt
  let mut h := mkExpectedPropHint proof ty
  let mut levels := #[gt]
  for _ in [:12] do
    let (a', b') := wrapAtDifference a b
    if a' == a && b' == b then break
    h := mkExpectedPropHint h a'
    levels := levels.push b'
    a := a'
    b := b'
  for t in levels.reverse do
    h := mkExpectedPropHint h t
  return mkExpectedPropHint h goal

open Lean Meta Elab _root_.Lean.Elab.Tactic in
local elab "exact_aligned " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let gt ← instantiateMVars (← g.getType)
  let proof ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← instantiateMVars proof
  g.assign (← alignProof proof gt)
  replaceMainGoal []

open Lean Meta Elab _root_.Lean.Elab.Tactic in
local elab "exact_opaque_pull_push " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let proof ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← instantiateMVars proof
  g.assign (← Langlands.Tactic.castWithOpaque #[``Functor.leftDerivedFunctor,
    ``Functor.rightDerivedFunctor, ``leftDerivedUpperStarCompOfEq,
    ``AlgebraicGeometry.ProEtale.CondensedRing.baseChangeMap] proof (← g.getType))
  replaceMainGoal []

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Introduce, as the local definition `h`, the square of the base change map in the goal that is
not `fourierStrictRestrictionSquare`. -/
local elab "let_galois_square " h:ident : tactic => withMainContext do
  let gt ← instantiateMVars (← getMainTarget)
  let some app := gt.find? fun x =>
      x.isAppOf ``AlgebraicGeometry.ProEtale.CondensedRing.baseChangeMap &&
        !(x.getAppArgs.back!.isAppOf ``fourierStrictRestrictionSquare)
    | throwError "let_galois_square: no such base change map"
  let sq := app.getAppArgs.back!
  let g ← getMainGoal
  let g ← g.define h.getId (← inferType sq) sq
  let (_, g) ← g.intro1P
  replaceMainGoal [g]

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Fourier

variable {κ : Type u} [Field κ]

set_option maxHeartbeats 15000 in
/-- The specialization maps of the strict target model are equivariant for every arithmetic
action `d : Ls^* C ⟶ C` of `σ` on a complex `C` on the strict target. -/
theorem isFourierTargetSpecializationEquivariant
    (C : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (endStrictTrait κ))
      Ab.{u + 1}) (condensedRingObj Λ (endStrictTrait κ))))
    (σ : Gal(endGenericClosure κ/endField κ)) :
    ∀ d, IsFourierTargetSpecializationEquivariant C σ d := by
  intro d
  unfold IsFourierTargetSpecializationEquivariant
  intro j i s₀ M φ sq
  exact_unchecked selfModelSpecialization_equivariant Λ j i φ rfl sq (φ.pullbackExchange Λ :) rfl C d

set_option maxHeartbeats 15000 in
/-- The specialization maps of the strict target model commute with every morphism of complexes
on the strict target. -/
theorem isFourierTargetSpecializationCompatible
    {C C' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (endStrictTrait κ))
      Ab.{u + 1}) (condensedRingObj Λ (endStrictTrait κ)))} (e : C ⟶ C') :
    IsFourierTargetSpecializationCompatible e := by
  unfold IsFourierTargetSpecializationCompatible
  intro j i
  exact_unchecked selfModelSpecialization_naturality Λ j i e

variable {X Y : Scheme.{u}} (p : X ⟶ Y) (b : Spec (.of (endRing κ)) ⟶ Y)

set_option maxHeartbeats 100000 in
/-- The canonical exchange on the strict target intertwines the actions descended from the
arithmetic source and target. -/
theorem isFourierStrictExchangeEquivariant
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure κ/endField κ)) : IsFourierStrictExchangeEquivariant p b B σ := by
  unfold IsFourierStrictExchangeEquivariant
  intro e s
  let_galois_square sq₂
  exact_opaque_pull_push baseChangeMap_app_paste_of_eq Λ (fourierStrictRestrictionSquare p b) sq₂
    (fourierStrictTargetMap_galois b σ) (fourierStrictSourceMap_galois p b σ)
    (fourierStrictRestrictionSquare p b) (baseChangeMap Λ sq₂ :) rfl B

set_option maxHeartbeats 32000 in
/-- The canonical exchange on the strict target commutes with derived extension of scalars. -/
theorem isFourierStrictExchangeCoefficientCompatible {Λ' : Sheaf (coherentTopology Profinite.{u})
    Ab.{u + 1}} [MonObj Λ'] [IsCommMonObj Λ'] (α : Λ ⟶ Λ') [IsMonHom α]
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) : IsFourierStrictExchangeCoefficientCompatible p b α B := by
  unfold IsFourierStrictExchangeCoefficientCompatible
  exact_aligned baseChangeMap_app_extendScalars Λ α (f' := fourierStrictProjection p b)
    (fourierStrictRestrictionSquare p b) (baseChangeMap Λ (fourierStrictRestrictionSquare p b) :) rfl
    (baseChangeMap Λ' (fourierStrictRestrictionSquare p b) :) rfl B

omit [MonObj Λ] [IsCommMonObj Λ] in
/-- The canonical exchange on the strict target commutes with the Galois action,
specialization and extension of scalars. -/
theorem isFourierStrictExchangeCoherent : IsFourierStrictExchangeCoherent p b :=
  fun Λ _ _ B ↦ ⟨fun σ ↦ ⟨isFourierStrictExchangeEquivariant Λ p b B σ,
    isFourierTargetSpecializationEquivariant Λ _ σ _,
    isFourierTargetSpecializationEquivariant Λ _ σ _⟩,
    isFourierTargetSpecializationCompatible Λ _,
    fun _ _ _ α _ ↦ isFourierStrictExchangeCoefficientCompatible Λ p b α B⟩

end Fourier

end Langlands.Henniart.Laumon
