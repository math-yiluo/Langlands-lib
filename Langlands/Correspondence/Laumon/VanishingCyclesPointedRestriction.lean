import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle

/-!
# The pointed local restriction of the vanishing-cycles triangle

This module proves the second part of `VanishingCyclesProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`), `exists_pointedRestriction`: for a complex `B`
on `X` and a geometric point `x` of the strict special fibre with separably closed field, the
stalk at `x` of the vanishing-cycles triangle of `B^nr` maps to the chosen triangle on the
specialization `strictLocalSpecialization` of the strict localization at `x`, with first
component the identification of stalks `strictLocalStalkIso` and second component the
restriction `strictNearbyStalkRestriction`; its third component is invertible when the
restriction is.

The square of the first two components is `chartSpecialization_comp_strictNearbyStalkRestriction`.
Both specializations are special-fibre pullbacks of units of derived adjunctions, and the
restriction to the strict localization is the base change map of a square of generic fibres; the
square reduces to the unit identity of mates, `CategoryTheory.unit_mateEquiv`, and to the
compatibility of the pullback comparison of a commutative square with the composition
isomorphisms, `pullbackSquareComparison_hom_app_comp_compOfEq_inv_app`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

/-- The square behind the pointed local restriction, in arbitrary categories. -/
private theorem pointedRestriction_aux {DX DS DP DG DU DV : Type*} [Category DX] [Category DS]
    [Category DP] [Category DG] [Category DU] [Category DV]
    {Li : DX ⥤ DS} {Lx : DS ⥤ DP} {Lxi : DX ⥤ DP} {Lp : DX ⥤ DU} {Ls : DU ⥤ DP}
    {Lj : DX ⥤ DG} {Rj : DG ⥤ DX} (adjj : Lj ⊣ Rj) {La : DU ⥤ DV} {Ra : DV ⥤ DU}
    (adja : La ⊣ Ra) {Lb : DG ⥤ DV} {Lap : DX ⥤ DV}
    (c₁ : Lxi ≅ Li ⋙ Lx) (c₂ : Lxi ≅ Lp ⋙ Ls) (d₁ : Lap ≅ Lp ⋙ La) (d₂ : Lap ≅ Lj ⋙ Lb)
    (K : DX) (ψ : Lp ⋙ La ⟶ Lj ⋙ Lb) (hψ : ψ.app K ≫ d₂.inv.app K = d₁.inv.app K)
    (β : Rj ⋙ Lp ⟶ Lb ⋙ Ra) (hβ : β = mateEquiv adjj adja ψ) :
    Lx.map (Li.map (adjj.unit.app K)) ≫
        (c₁.inv.app (Rj.obj (Lj.obj K)) ≫ c₂.hom.app (Rj.obj (Lj.obj K)) ≫
          Ls.map (β.app (Lj.obj K)) ≫ Ls.map (Ra.map (d₂.inv.app K))) =
      (c₁.symm.app K ≪≫ c₂.app K).hom ≫
        Ls.map (adja.unit.app (Lp.obj K) ≫ Ra.map (d₁.inv.app K)) := by
  subst hβ
  have h1 := c₁.inv.naturality (adjj.unit.app K)
  have h2 := c₂.hom.naturality (adjj.unit.app K)
  have h3 := unit_mateEquiv adjj adja ψ K
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h1 h2 h3
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, ← Ls.map_comp_assoc, h3, ← Ls.map_comp,
    Category.assoc, ← Ra.map_comp, hψ]

universe v₁ v₂ u₁ u₂ in
/-- The component `α.app X`, as a definition that is not a structure projection. The kernel
compares two applications of a definition argument by argument, while it unfolds a projection such
as `NatTrans.app` before comparing its arguments; for the exchange morphisms below, whose arguments
agree only up to unfolding, the latter is too expensive. -/
private def natApp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}
    (α : F ⟶ G) (X : C) : F.obj X ⟶ G.obj X :=
  α.app X

/-- The square behind the pointed local restriction, with the base change map written as an
exchange morphism, with a functor `Lε` equal to `Lj` and with a morphism `η` equal to the unit, in
arbitrary categories. -/
private theorem pointedRestriction_aux' {DX DS DP DG DU DV : Type*} [Category DX] [Category DS]
    [Category DP] [Category DG] [Category DU] [Category DV]
    {Li : DX ⥤ DS} {Lx : DS ⥤ DP} {Lxi : DX ⥤ DP} {Lp : DX ⥤ DU} {Ls : DU ⥤ DP}
    {Lj Lε : DX ⥤ DG} {Rj : DG ⥤ DX} (adjj : Lj ⊣ Rj) {La : DU ⥤ DV} {Ra : DV ⥤ DU}
    (adja : La ⊣ Ra) {Lb : DG ⥤ DV} {Lap : DX ⥤ DV}
    (c₁ : Lxi ≅ Li ⋙ Lx) (c₂ : Lxi ≅ Lp ⋙ Ls) (d₁ : Lap ≅ Lp ⋙ La) (d₂ : Lap ≅ Lε ⋙ Lb)
    (e : Lp ⋙ La ≅ Lj ⋙ Lb) (hε : Lε = Lj) (K : DX) (η : K ⟶ Rj.obj (Lε.obj K))
    (hη : HEq η (adjj.unit.app K))
    (he : e.hom.app K ≫ eqToHom (by rw [hε]) ≫ d₂.inv.app K = d₁.inv.app K) :
    Lx.map (Li.map η) ≫
        (c₁.inv.app (Rj.obj (Lε.obj K)) ≫ c₂.hom.app (Rj.obj (Lε.obj K)) ≫
          Ls.map (natApp (Adjunction.exchangeRight adjj adja e) (Lε.obj K)) ≫
            Ls.map (Ra.map (d₂.inv.app K))) =
      (c₁.symm.app K ≪≫ c₂.app K).hom ≫
        Ls.map (adja.unit.app (Lp.obj K) ≫ Ra.map (d₁.inv.app K)) := by
  subst hε
  obtain rfl := eq_of_heq hη
  simp only [eqToHom_refl, Category.id_comp] at he
  exact pointedRestriction_aux adjj adja c₁ c₂ d₁ d₂ K e.hom he _
    (Adjunction.exchangeRight_eq_mateEquiv adjj adja e)

end Abstract

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The pullback comparison of a commutative square, followed by the inverse of the composition
isomorphism along the square, is the inverse of the composition isomorphism of the other side. -/
theorem pullbackSquareComparison_hom_app_comp_compOfEq_inv_app {X Y X' Y' : Scheme.{u}}
    {p : X ⟶ Y} {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq g' p' p g)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))) :
    (pullbackSquareComparison Λ sq).hom.app K ≫
        (leftDerivedUpperStarCompOfEq Λ sq.w).inv.app K =
      (leftDerivedUpperStarComp Λ p' g).inv.app K := by
  have key : ∀ {q : X' ⟶ Y} (w : g' ≫ p = q) (e : L((q)^*⟦Λ⟧).obj K = L((g' ≫ p)^*⟦Λ⟧).obj K),
      eqToHom e ≫ (leftDerivedUpperStarComp Λ g' p).hom.app K ≫
        (leftDerivedUpperStarCompOfEq Λ w).inv.app K = 𝟙 _ := by
    intro q w e
    subst w
    rw [eqToHom_refl, Category.id_comp]
    exact (leftDerivedUpperStarComp Λ g' p).hom_inv_id_app K
  rw [pullbackSquareComparison_hom_app, Category.assoc, Category.assoc, key sq.w,
    Category.comp_id]

/-- `pullbackSquareComparison_hom_app_comp_compOfEq_inv_app` with a functor `G` equal to the
pullback along `p` in place of it. -/
theorem pullbackSquareComparison_hom_app_comp_eqToHom_comp_compOfEq_inv_app
    {X Y X' Y' : Scheme.{u}} {p : X ⟶ Y} {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X}
    (sq : CommSq g' p' p g)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y)))
    {G : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y)) ⥤ DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))}
    (hG : G = L((p)^*⟦Λ⟧)) (d : L((p' ≫ g)^*⟦Λ⟧) ≅ G ⋙ L((g')^*⟦Λ⟧))
    (hd : HEq d (leftDerivedUpperStarCompOfEq Λ sq.w))
    (h : (L((p)^*⟦Λ⟧) ⋙ L((g')^*⟦Λ⟧)).obj K = (G ⋙ L((g')^*⟦Λ⟧)).obj K) :
    (pullbackSquareComparison Λ sq).hom.app K ≫ eqToHom h ≫ d.inv.app K =
      (leftDerivedUpperStarComp Λ p' g).inv.app K := by
  subst hG
  obtain rfl := eq_of_heq hd
  rw [eqToHom_refl, Category.id_comp]
  exact pullbackSquareComparison_hom_app_comp_compOfEq_inv_app Λ sq K

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Refine the main goal with `pointedRestriction_aux'`. The component of the exchange morphism in
the goal is first written with `natApp`, with the same arguments, and the functor `Lε` and the
complex `K` are taken from its argument. -/
local elab "refine_pointedRestriction" : tactic => withMainContext do
  let gt ← instantiateMVars (← getMainTarget)
  let some e := gt.find? (fun e => e.isAppOfArity ``NatTrans.app 8 &&
      (e.getArg! 6).isAppOf ``Adjunction.exchangeRight)
    | throwError "no exchange morphism in the goal"
  let y := (e.getArg! 7).consumeMData
  unless y.isAppOfArity ``Functor.obj 6 do throwError "unexpected argument {y}"
  let lε ← Term.exprToSyntax (y.getArg! 4)
  let k ← Term.exprToSyntax (y.getArg! 5)
  let e' ← mkAppOptM ``natApp (e.getAppArgs.map some)
  let g ← getMainGoal
  let gtNew := gt.replace fun x => if x == e then some e' else none
  -- The type ascription to `gtNew` makes the kernel compare the conclusion of the lemma with
  -- `gtNew`, whose `natApp` it compares argument by argument, before comparing `gtNew` with `gt`.
  let g' ← mkFreshExprSyntheticOpaqueMVar gtNew (← g.getTag)
  g.assign (← mkExpectedTypeHint (← mkExpectedTypeHint g' gtNew) gt)
  replaceMainGoal [g'.mvarId!]
  evalTactic (← `(tactic|
    refine pointedRestriction_aux' (Lε := $lε) (K := $k) _ _ _ _ _ _ _ ?hε _ ?hη ?he))

/-- The square of the pointed local restriction: `Lx^*` of the specialization of `B^nr`, followed
by the restriction of nearby cycles to the strict localization at `x`, is the identification of
the stalks followed by the specialization on the strict localization. -/
theorem chartSpecialization_comp_strictNearbyStalkRestriction
    {F : Type u} [Field F] [IsSepClosed F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    L((x)^*⟦Λ⟧).map (chartSpecialization Λ f (strictChartPullback Λ ι f B)) ≫
        strictNearbyStalkRestriction Λ x B =
      (strictLocalStalkIso Λ f x (strictChartPullback Λ ι f B)).hom ≫
        strictLocalSpecialization Λ f x B := by
  rw [chartSpecialization_eq]
  unfold strictNearbyStalkRestriction strictLocalStalkIso strictLocalSpecialization
    CondensedRing.baseChangeMap
  dsimp only
  refine_pointedRestriction
  case hε => rfl
  case hη => exact HEq.rfl
  case he =>
    refine pullbackSquareComparison_hom_app_comp_eqToHom_comp_compOfEq_inv_app Λ _ _ ?hG _ ?hd _
    case hG => rfl
    case hd => exact HEq.rfl

/-- The image under `Lx^*` of the vanishing-cycles triangle of a complex on a strict chart is
distinguished. -/
theorem mapTriangle_chartVanishingTriangle_upperStar_distinguished
    {F : Type u} [Field F] [IsSepClosed F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    (L((x)^*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f K) ∈ distTriang _ :=
  (L((x)^*⟦Λ⟧)).map_distinguished _ (chosenCoconeTriangle_distinguished _)

/-- The pointed local restriction of the vanishing-cycles triangle: a morphism from `Lx^*` of
the vanishing-cycles triangle of `B^nr` to the triangle on the specialization of the strict
localization at `x`, whose first component is the identification of the stalks and whose second
component is the restriction of nearby cycles to the strict localization. -/
theorem exists_pointedRestriction
    {F : Type u} [Field F] [IsSepClosed F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    ∃ θ : (L((x)^*⟦Λ⟧)).mapTriangle.obj
          (chartVanishingTriangle Λ f (strictChartPullback Λ ι f B)) ⟶
        chosenCoconeTriangle (strictLocalSpecialization Λ f x B),
      θ.hom₁ = (strictLocalStalkIso Λ f x (strictChartPullback Λ ι f B)).hom ∧
        θ.hom₂ = strictNearbyStalkRestriction Λ x B ∧
        (IsIso (strictNearbyStalkRestriction Λ x B) → IsIso θ.hom₃) := by
  obtain ⟨θ, h₁, h₂⟩ := exists_triangle_hom_of_comm
    (mapTriangle_chartVanishingTriangle_upperStar_distinguished Λ f x _)
    (chosenCoconeTriangle_distinguished _) _ _
    (chartSpecialization_comp_strictNearbyStalkRestriction Λ f x B)
  refine ⟨θ, h₁, h₂, fun h => ?_⟩
  have i₁ : IsIso θ.hom₁ := by rw [h₁]; exact Iso.isIso_hom _
  have i₂ : IsIso θ.hom₂ := by rw [h₂]; exact h
  exact isIso₃_of_isIso₁₂ θ (mapTriangle_chartVanishingTriangle_upperStar_distinguished Λ f x _)
    (chosenCoconeTriangle_distinguished _) i₁ i₂

end Langlands.Henniart.Laumon
