import Langlands.Geometry.LambdaAdicCohomologyPullbackReduction
import WeilConjectures.TraceFormula.Specialization.NearbyCompactSupportExchange
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.Coherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DualizingFieldChange.Comp

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# The proper pushforward comparison for `ℚ̄_ℓ`-coefficients

Let `Ω` be an algebraically closed field of characteristic different from `ℓ`, and let `X` be
a separated scheme of finite type over `Ω` that is proper, with structure morphism `a_X`.
For a proper morphism the package `weil-conjectures` provides an isomorphism
`Ra_! ≅ Ra_*` on bounded constructible `ℚ̄_ℓ`-complexes
(`boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl`). Graded at degree `i`, it identifies
compactly supported pro-étale cohomology `proEtaleCohomology ℓ X i` with the cohomology
`pushforwardCohomology ℓ X i` of the derived pushforward to the point (`properPushforwardIso`).

This module proves that this identification carries the proper pullback `proEtalePullback`
along a proper `g : Y ⟶ X` to `pushforwardPullback` of the identification
`ι (Lg^* M) = Lg^* (ι M)` (`properPushforwardIso_pullback`). Hence
`ProperPushforwardComparisonStatement` holds (`properPushforwardComparisonStatement`).

The proof is a diagram chase among the coherences of the package: `Ra_! ≅ Ra_*` is compatible
with composition (`boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_comp`) and natural,
and the composition isomorphism `Ra_{X,*} Rg_* ≅ Ra_{Y,*}` is the conjugate of the
composition isomorphism of derived pullbacks.

The tactic `align_exact` defined here closes a goal by a term whose type differs from the goal
only in proof subterms and in subterms that agree by unfolding. It first replaces the
differing proofs, so that the kernel does not have to unfold compositions of morphisms to
compare them.
-/

namespace Langlands.Geometry.LambdaAdicRealization.AlignExact

open Lean Meta in
/-- Walk `g` (from the goal) and `t` (from the type of a term) in parallel, descending through
applications with the same head and arity and through binders, and collect the pairs of
differing closed proof subterms. Other differences are left alone; they are checked by
definitional unfolding afterwards. -/
partial def collectProofPairs (g t : Expr) (acc : IO.Ref (Array (Expr × Expr))) :
    MetaM Unit := do
  if g == t then return
  if !g.hasLooseBVars && !t.hasLooseBVars && (← isProof g) then
    acc.modify (·.push (g, t))
    return
  match g, t with
  | .mdata _ a, _ => collectProofPairs a t acc
  | _, .mdata _ b => collectProofPairs g b acc
  | .app .., .app .. =>
    let as1 := g.getAppArgs
    let as2 := t.getAppArgs
    if g.getAppFn == t.getAppFn && as1.size == as2.size then
      for i in [0:as1.size] do
        collectProofPairs as1[i]! as2[i]! acc
  | .lam _ t1 b1 _, .lam _ t2 b2 _ | .forallE _ t1 b1 _, .forallE _ t2 b2 _ =>
    collectProofPairs t1 t2 acc
    collectProofPairs b1 b2 acc
  | _, _ => return

open Lean Meta Elab Tactic in
/-- `align_exact t` closes the goal with `t` after replacing each closed proof subterm of the
goal that differs from the corresponding proof subterm of the type of `t` by the latter, along
`congrArg motive (proof_irrel _ _)`. The goal and the type of `t` are then syntactically closer,
which spares the kernel from unfolding compositions only to compare proofs (for instance a
proof stored as an auxiliary constant `foo._proof_n` against the same proof written out). -/
elab "align_exact " t:term : tactic => withMainContext do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let ty ← Core.betaReduce (← instantiateMVars (← inferType e))
  let acc ← IO.mkRef #[]
  collectProofPairs (← instantiateMVars (← getMainTarget)) ty acc
  let mut done : Array Expr := #[]
  for (b, a) in ← acc.get do
    if done.contains b then continue
    done := done.push b
    let mvarId ← getMainGoal
    let target ← instantiateMVars (← mvarId.getType)
    if (target.find? (· == b)).isNone then continue
    let (newTarget, eqPrf) ← withLocalDeclD `h (← inferType b) fun x => do
      let body := target.replace fun e' => if e' == b then some x else none
      let eqPrf ← mkCongrArg (← mkLambdaFVars #[x] body) (← mkAppM ``proof_irrel #[b, a])
      return (body.replaceFVar x a, eqPrf)
    replaceMainGoal [← mvarId.replaceTargetEq newTarget eqPrf]
  let mvarId ← getMainGoal
  unless ← isDefEq ty (← instantiateMVars (← mvarId.getType)) do
    throwError "align_exact: the type of the term does not match the goal"
  mvarId.assign e
  replaceMainGoal []

end Langlands.Geometry.LambdaAdicRealization.AlignExact

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open EtaleInverseImage EtaleTorsorTrace Langlands.Shimura.Coefficients

-- The small-hom localization used by `derivedPushforwardPullback`.
attribute [local instance 30000] cohomologyPullbackReductionDerived

section Bridge

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The composition isomorphism of derived pushforwards followed by the cast along
`p ≫ q = pq` is the conjugate of `leftDerivedUpperStarCompOfEq`. -/
theorem rightDerivedLowerStarComp_hom_app_eqToIso {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    {pq : A ⟶ C} (w : p ≫ q = pq)
    (K : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology A) Ab.{u + 1})
      (rationalRing ℓ A))) :
    ((rightDerivedLowerStarComp (Profinite.padicAlgClRingObj ℓ) p q).hom.app K ≫
        (eqToIso (congrArg (fun h ↦ (lowerStar (Profinite.padicAlgClRingObj ℓ) h).rightDerivedFunctor)
          w)).hom.app K :
      (lowerStar (Profinite.padicAlgClRingObj ℓ) q).rightDerivedFunctor.obj
          ((lowerStar (Profinite.padicAlgClRingObj ℓ) p).rightDerivedFunctor.obj K) ⟶
        (lowerStar (Profinite.padicAlgClRingObj ℓ) pq).rightDerivedFunctor.obj K) =
      (conjugateIsoEquiv (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) pq)
        ((derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) q).comp
          (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) p))
        (leftDerivedUpperStarCompOfEq (Profinite.padicAlgClRingObj ℓ) w).symm).inv.app K := by
  subst w
  simp [rightDerivedLowerStarComp, leftDerivedUpperStarCompOfEq, conjugateIsoEquiv]

end Bridge

section Proper

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime]
  [Fact (ringChar Ω ≠ ℓ)]

/-- The inverse of the composition isomorphism `R(f ≫ a)_! ≅ Rf_! ⋙ Ra_!` through the
identifications `Rh_! ≅ Rh_*` of proper morphisms. -/
theorem lowerShriekComp_inv_app_eq {X Y Z : Over (Spec (.of Ω))} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (f : Y ⟶ X) (a : X ⟶ Z) [IsProper f.left] [IsProper a.left] [IsProper (f ≫ a).left]
    (N : Realized ℓ Y.left) :
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ f a).inv.app N =
      (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ a).hom.app
          ((boundedConstructibleLowerShriek ℓ f).obj N) ≫
        (boundedConstructibleLowerStar ℓ a).map
          ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f).hom.app N) ≫
        (boundedConstructibleLowerStarComp ℓ f a).hom.app N ≫
        (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (f ≫ a)).inv.app N := by
  have h := boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_comp ℓ f a N
  rw [← cancel_epi ((boundedConstructibleLowerShriekComp_padicAlgCl ℓ f a).hom.app N),
    Iso.hom_inv_id_app, reassoc_of% h, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]

/-- For proper `f : Y ⟶ X` and `a : X ⟶ Z` with `f ≫ a = b`, the isomorphism
`Ra_! Rf_* ≅ Ra_* Rf_* ≅ Rb_*` agrees with `Ra_! Rf_* ≅ Ra_! Rf_! ≅ Rb_! ≅ Rb_*`. -/
theorem lowerShriekIsoLowerStar_compOfEq {X Y Z : Over (Spec (.of Ω))} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (f : Y ⟶ X) (a : X ⟶ Z) {b : Y ⟶ Z} (w : f ≫ a = b) [IsProper f.left] [IsProper a.left]
    [IsProper b.left] (N : Realized ℓ Y.left) :
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ a).hom.app
        ((boundedConstructibleLowerStar ℓ f).obj N) ≫
      (boundedConstructibleLowerStarCompOfEq ℓ f a w).hom.app N =
    (boundedConstructibleLowerShriek ℓ a).map
        ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f).inv.app N) ≫
      (boundedConstructibleLowerShriekComp_padicAlgCl ℓ f a).inv.app N ≫ eqToHom (by rw [w]) ≫
      (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ b).hom.app N := by
  subst w
  rw [boundedConstructibleLowerStarCompOfEq_rfl, lowerShriekComp_inv_app_eq f a N]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
    Iso.inv_hom_id_app]
  rw [(boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ a).hom.naturality_assoc,
    ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- For proper `g : Y ⟶ X` over the point, `Ra_{X,!} Rg_* ≅ Ra_{X,*} Rg_* ≅ Ra_{Y,*}` agrees
with `Ra_{X,!} Rg_* ≅ Ra_{X,!} Rg_! ≅ Ra_{Y,!} ≅ Ra_{Y,*}`. -/
theorem lowerShriekIsoLowerStar_toPoint_comp {X Y : SeparatedFiniteType Ω}
    [IsProper X.base.hom] [IsProper Y.base.hom] (g : Y.base ⟶ X.base) [IsProper g.left]
    (N : Realized ℓ Y.base.left) :
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint X.base)).hom.app
        ((boundedConstructibleLowerStar ℓ g).obj N) ≫
      (boundedConstructibleLowerStarCompOfEq ℓ g (toPoint X.base) (comp_toPoint g)).hom.app N =
    (boundedConstructibleLowerShriek ℓ (toPoint X.base)).map
        ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ g).inv.app N) ≫
      (boundedConstructibleLowerShriekCompToPoint ℓ g).hom.app N ≫
      (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint Y.base)).hom.app N := by
  rw [boundedConstructibleLowerShriekCompToPoint_hom_app, Category.assoc]
  exact lowerShriekIsoLowerStar_compOfEq g (toPoint X.base) (comp_toPoint g) N

omit [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] in
/-- `derivedPushforwardPullback` through the conjugate of `leftDerivedUpperStarCompOfEq`. -/
theorem derivedPushforwardPullback_eq_conjugate {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base)
    {K : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X.base.left) Ab.{u + 1})
      (rationalRing ℓ X.base.left))}
    {K' : DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology Y.base.left) Ab.{u + 1})
      (rationalRing ℓ Y.base.left))}
    (a : (upperStar (Profinite.padicAlgClRingObj ℓ) g.left).leftDerivedFunctor.obj K ⟶ K') :
    derivedPushforwardPullback g a =
      (lowerStar (Profinite.padicAlgClRingObj ℓ) (toPoint X.base).left).rightDerivedFunctor.map
          (CategoryStruct.comp (X := K)
            ((derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) g.left).unit.app K)
            ((lowerStar (Profinite.padicAlgClRingObj ℓ) g.left).rightDerivedFunctor.map a)) ≫
        (conjugateIsoEquiv
          (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) (toPoint Y.base).left)
          ((derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ)
            (toPoint X.base).left).comp
            (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) g.left))
          (leftDerivedUpperStarCompOfEq (Profinite.padicAlgClRingObj ℓ)
            (left_comp_toPoint_left g)).symm).inv.app K' := by
  unfold derivedPushforwardPullback
  align_exact congrArg
    ((lowerStar (Profinite.padicAlgClRingObj ℓ) (toPoint X.base).left).rightDerivedFunctor.map
      (CategoryStruct.comp (X := K)
        ((derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) g.left).unit.app K)
        ((lowerStar (Profinite.padicAlgClRingObj ℓ) g.left).rightDerivedFunctor.map a)) ≫ ·)
    (rightDerivedLowerStarComp_hom_app_eqToIso ℓ g.left (toPoint X.base).left
      (left_comp_toPoint_left g) K')

/-- On a proper scheme, compactly supported cohomology `H^i_c` is the cohomology of the derived
pushforward to the point, through `Ra_! ≅ Ra_*`. -/
noncomputable def properPushforwardIso (X : SeparatedFiniteType Ω) [IsProper X.base.hom]
    (i : ℤ) :
    proEtaleCohomology ℓ X i ≅
      (ProEtale.boundedConstructible (rationalRing ℓ X.base.left)).ι ⋙
        pushforwardCohomology ℓ X i :=
  Functor.isoWhiskerRight
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint X.base))
    (pointGrade ℓ Ω i)

set_option maxHeartbeats 400000 in
/-- The diagram chase behind `lowerShriekIsoLowerStar_proEtalePullback`, with the isomorphisms
and the adjunction abstracted as variables: from the comparison `hD` of the two composites
`Ra_{X,!} Rg_* ≅ Ra_{Y,*}` and the naturality `hN` of `Ra_{X,!} ≅ Ra_{X,*}` along the unit. -/
theorem lowerShriekIsoLowerStar_proEtalePullback_aux {X Y : SeparatedFiniteType Ω}
    [IsProper X.base.hom] [IsProper Y.base.hom] (g : Y.base ⟶ X.base) [IsProper g.left]
    (M : Realized ℓ X.base.left)
    (A : type_of% (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint X.base)))
    (B : type_of% (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint Y.base)))
    (C : type_of% (boundedConstructibleLowerStarCompOfEq ℓ g (toPoint X.base) (comp_toPoint g)))
    (G : type_of% (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ g))
    (P : type_of% (boundedConstructibleLowerShriekCompToPoint ℓ g))
    (adj : type_of% (boundedConstructibleUpperStarLowerStarAdjunction ℓ g))
    (hD : A.hom.app ((boundedConstructibleLowerStar ℓ g).obj
          ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M)) ≫
        C.hom.app ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M) =
      (boundedConstructibleLowerShriek ℓ (toPoint X.base)).map
          (G.inv.app ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M)) ≫
        P.hom.app ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M) ≫
        B.hom.app ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M))
    (hN : (boundedConstructibleLowerShriek ℓ (toPoint X.base)).map (X := M) (adj.unit.app M) ≫
        A.hom.app _ = A.hom.app M ≫ (boundedConstructibleLowerStar ℓ (toPoint X.base)).map
          (X := M) (adj.unit.app M)) :
    A.hom.app M ≫ (boundedConstructibleLowerStar ℓ (toPoint X.base)).map (adj.unit.app M) ≫
        C.hom.app ((ordinaryPullback ℓ g).obj M) =
      (boundedConstructibleLowerShriek ℓ (toPoint X.base)).map (X := M) (adj.unit.app M) ≫
        (boundedConstructibleLowerShriek ℓ (toPoint X.base)).map
          (G.inv.app ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M)) ≫
        CategoryStruct.comp
          (Y := (boundedConstructibleLowerShriek ℓ (toPoint Y.base)).obj
            ((ordinaryPullback ℓ g).obj M))
          (P.hom.app ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M))
          (B.hom.app ((ordinaryPullback ℓ g).obj M)) := by
  rw [← reassoc_of% hN, hD]

set_option maxHeartbeats 400000 in
/-- Proper pullback through `Ra_! ≅ Ra_*`, on bounded constructible complexes: the unit of
`Lg^* ⊣ Rg_*` pushed to the point and the composition `Ra_{X,*} Rg_* ≅ Ra_{Y,*}`. -/
theorem lowerShriekIsoLowerStar_proEtalePullback {X Y : SeparatedFiniteType Ω}
    [IsProper X.base.hom] [IsProper Y.base.hom] (g : Y.base ⟶ X.base) [IsProper g.left]
    (M : Realized ℓ X.base.left) :
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint X.base)).hom.app M ≫
        (boundedConstructibleLowerStar ℓ (toPoint X.base)).map
          ((boundedConstructibleUpperStarLowerStarAdjunction ℓ g).unit.app M) ≫
        (boundedConstructibleLowerStarCompOfEq ℓ g (toPoint X.base) (comp_toPoint g)).hom.app
          ((ordinaryPullback ℓ g).obj M) =
      proEtalePullback ℓ g M ≫
        (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint Y.base)).hom.app
          ((ordinaryPullback ℓ g).obj M) := by
  have hD := lowerShriekIsoLowerStar_toPoint_comp g
    ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M)
  have hN := (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint X.base)).hom.naturality
    (X := M) ((boundedConstructibleUpperStarLowerStarAdjunction ℓ g).unit.app M)
  rw [proEtalePullback]
  simp only [Category.assoc]
  exact lowerShriekIsoLowerStar_proEtalePullback_aux g M
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint X.base))
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint Y.base))
    (boundedConstructibleLowerStarCompOfEq ℓ g (toPoint X.base) (comp_toPoint g))
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ g)
    (boundedConstructibleLowerShriekCompToPoint ℓ g)
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ g) hD hN

/-- `Rg_*` of the identification `ι (Lg^* M) = Lg^* (ι M)` after the unit is the unit. -/
theorem unit_comp_map_upperStarCompatibility_inv {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (M : Realized ℓ X.base.left) :
    (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) g.left).unit.app
        ((ProEtale.boundedConstructible
          (ProEtale.condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.base.left)).ι.obj M) ≫
      (lowerStar (Profinite.padicAlgClRingObj ℓ) g.left).rightDerivedFunctor.map
        ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ
          g).inv.app M) =
    (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) g.left).unit.app
      ((ProEtale.boundedConstructible
        (ProEtale.condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.base.left)).ι.obj M) := by
  have hmap : (lowerStar (Profinite.padicAlgClRingObj ℓ) g.left).rightDerivedFunctor.map
      ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ
        g).inv.app M) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [hmap]
  exact Category.comp_id _

set_option maxHeartbeats 400000 in
/-- The proper pullback through `Ra_! ≅ Ra_*` is `derivedPushforwardPullback` of the
identification `ι (Lg^* M) = Lg^* (ι M)`. -/
theorem lowerShriekIsoLowerStar_derivedPushforwardPullback {X Y : SeparatedFiniteType Ω}
    [IsProper X.base.hom] [IsProper Y.base.hom] (g : Y.base ⟶ X.base) [IsProper g.left]
    (M : Realized ℓ X.base.left) :
    (ProEtale.boundedConstructible (rationalRing ℓ (Spec (.of Ω)))).ι.map
        ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint X.base)).hom.app M) ≫
      derivedPushforwardPullback g
        ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ
          g).inv.app M) =
    (ProEtale.boundedConstructible (rationalRing ℓ (Spec (.of Ω)))).ι.map
        (proEtalePullback ℓ g M) ≫
      (ProEtale.boundedConstructible (rationalRing ℓ (Spec (.of Ω)))).ι.map
        ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint Y.base)).hom.app
          ((ordinaryPullback ℓ g).obj M)) := by
  have hE := congrArg (fun φ ↦ φ.hom) (lowerShriekIsoLowerStar_proEtalePullback g M)
  simp only [ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleLowerStar_map_hom,
    boundedConstructibleUpperStarLowerStarAdjunction_unit_app_hom',
    boundedConstructibleLowerStarCompOfEq_hom_app_hom] at hE
  rw [derivedPushforwardPullback_eq_conjugate, unit_comp_map_upperStarCompatibility_inv]
  simp only [ObjectProperty.ι_map, ObjectProperty.ι_obj, Functor.comp_obj] at hE ⊢
  align_exact hE

set_option maxHeartbeats 400000 in
/-- The proper pullback on compactly supported cohomology, through `Ra_! ≅ Ra_*`, is
`pushforwardPullback` of the identification `ι (Lg^* M) = Lg^* (ι M)`. -/
theorem properPushforwardIso_pullback {X Y : SeparatedFiniteType Ω} [IsProper X.base.hom]
    [IsProper Y.base.hom] (g : Y.base ⟶ X.base) [IsProper g.left] (i : ℤ)
    (M : Realized ℓ X.base.left) :
    (properPushforwardIso X i).hom.app M ≫
        pushforwardPullback g
          ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ g).inv.app
            M) i =
      (pointGrade ℓ Ω i).map (proEtalePullback ℓ g M) ≫
        (properPushforwardIso Y i).hom.app ((ordinaryPullback ℓ g).obj M) := by
  have h := congrArg (gradedHom ℓ Ω (-i)).map
    (lowerShriekIsoLowerStar_derivedPushforwardPullback g M)
  simp only [CategoryTheory.Functor.map_comp] at h
  exact h

variable (ℓ Ω) in
/-- The pushforward comparison on proper schemes. -/
noncomputable def properPushforwardComparison : ProperPushforwardComparison ℓ Ω where
  iso X _ i := properPushforwardIso X i
  pullback g _ i M := properPushforwardIso_pullback g i M

end Proper

/-- `ProperPushforwardComparisonStatement` holds. -/
theorem properPushforwardComparisonStatement : ProperPushforwardComparisonStatement.{u} := by
  intro k _ _ Ω _ _ _ ℓ _ hℓ
  let : Fact (ringChar Ω).Prime := ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
  let : Fact (ringChar Ω ≠ ℓ) := ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
  exact ⟨properPushforwardComparison ℓ Ω⟩

end Langlands.Geometry.LambdaAdicRealization
