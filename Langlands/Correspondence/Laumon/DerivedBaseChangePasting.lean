import Langlands.Correspondence.Laumon.DerivedPullbackCoherence
import Langlands.Tactic.AbstractDefinitionalEquality
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.SmoothPadicAlgCl
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BaseChangePaste
import WeilConjectures.TraceFormula.Specialization.ExchangeOnProper

/-!
# Pasting and factorization of derived base change

Horizontal pasting of pullback comparisons gives horizontal pasting of their right mates.
For the square given by a factorization of a morphism, the pushforward compositor and
the counit give the base change map after removing the pullback along the identity.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Adjunction

variable {A B A' B' A'' B'' : Type*}
  [Category A] [Category B] [Category A'] [Category B'] [Category A''] [Category B'']
  {L : B ⥤ A} {R : A ⥤ B} {L' : B' ⥤ A'} {R' : A' ⥤ B'}
  {L'' : B'' ⥤ A''} {R'' : A'' ⥤ B''}
  {G₁ : B ⥤ B'} {G₁' : A ⥤ A'} {G₂ : B' ⥤ B''} {G₂' : A' ⥤ A''}
  {G : B ⥤ B''} {G' : A ⥤ A''}

/-- Horizontal pasting for transformations given by the right mates of square comparisons. -/
private theorem baseChange_app_paste_of_eq_exchangeRight
    (a : L ⊣ R) (a' : L' ⊣ R') (a'' : L'' ⊣ R'')
    (θ₁ : G₁ ⋙ L' ≅ L ⋙ G₁') (θ₂ : G₂ ⋙ L'' ≅ L' ⋙ G₂') (θ : G ⋙ L'' ≅ L ⋙ G')
    (c : G ≅ G₁ ⋙ G₂) (c' : G' ≅ G₁' ⋙ G₂')
    (β₁ : R ⋙ G₁ ⟶ G₁' ⋙ R') (β₂ : R' ⋙ G₂ ⟶ G₂' ⋙ R'') (β : R ⋙ G ⟶ G' ⋙ R'')
    (h₁ : β₁ = Adjunction.exchangeRight a a' θ₁)
    (h₂ : β₂ = Adjunction.exchangeRight a' a'' θ₂)
    (h : β = Adjunction.exchangeRight a a'' θ)
    (hc : ∀ M : B, L''.map (c.hom.app M) ≫ θ₂.hom.app (G₁.obj M) ≫ G₂'.map (θ₁.hom.app M) =
      θ.hom.app M ≫ c'.hom.app (L.obj M)) (K : A) :
    c.hom.app (R.obj K) ≫ G₂.map (β₁.app K) ≫ β₂.app (G₁'.obj K) =
      β.app K ≫ R''.map (c'.hom.app K) := by
  subst β₁ β₂ β
  exact Adjunction.exchangeRight_app_paste a a' a'' θ₁ θ₂ θ c c' hc K

/-- The transpose determined by a composition of left adjoints has the counit of the
intermediate adjunction after the pushforward compositor. -/
private theorem eq_map_comp_counit_of_mate
    {C D E : Type*} [Category C] [Category D] [Category E]
    {L : D ⥤ C} {R : C ⥤ D} {H : E ⥤ D} {G : D ⥤ E}
    {Q : E ⥤ C} {U : C ⥤ E} (a : L ⊣ R) (b : H ⊣ G) (q : Q ⊣ U)
    (c : Q ≅ H ⋙ L) (N : C) (m : H.obj (U.obj N) ⟶ R.obj N)
    (hm : L.map m ≫ a.counit.app N = c.inv.app (U.obj N) ≫ q.counit.app N) :
    m = H.map ((conjugateIsoEquiv (b.comp a) q c).inv.app N) ≫ b.counit.app (R.obj N) := by
  apply (a.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, hm, Functor.map_comp, Category.assoc]
  simpa only [conjugateIsoEquiv_apply_inv, Functor.comp_map, Functor.comp_obj,
    Adjunction.comp_counit_app, Category.assoc] using
    (conjugateEquiv_counit q (b.comp a) c.inv N).symm

/-- The formal computation behind `baseChangeMap_app_through_factorization`: two pasting
equations through a common morphism `bo`, an identity removing `w' ≫ i`, and a right inverse
`ci` of `ch`. -/
private theorem through_factorization_aux {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {P Q S M N : C} {Y Y' Z : D}
    {ci : Q ⟶ P} {ch : P ⟶ Q} {r₁ : Q ⟶ S} {r₂ : S ⟶ F.obj Z} {bo : P ⟶ F.obj Y}
    {w : Y ⟶ Z} {x : P ⟶ M} {m : M ⟶ N} {bt : N ⟶ F.obj Y'} {w' : Y ⟶ Y'} {i : Y' ⟶ Y}
    {cb : N ⟶ F.obj Y}
    (hci : ci ≫ ch = 𝟙 Q) (h₁ : ch ≫ r₁ ≫ r₂ = bo ≫ F.map w)
    (h₂ : x ≫ m ≫ bt = bo ≫ F.map w') (hi : w' ≫ i = 𝟙 Y)
    (hcb : cb = bt ≫ F.map i ≫ 𝟙 (F.obj Y)) :
    ci ≫ x ≫ m ≫ cb ≫ F.map w = r₁ ≫ r₂ := by
  subst hcb
  have e : x ≫ m ≫ (bt ≫ F.map i ≫ 𝟙 (F.obj Y)) ≫ F.map w = bo ≫ F.map w := by
    simp only [Category.comp_id, Category.assoc]
    rw [reassoc_of% h₂, ← F.map_comp_assoc, hi, F.map_id, Category.id_comp]
  rw [e, ← h₁, ← Category.assoc, hci, Category.id_comp]

/-- The component of a transformation given by `β`, the whiskered `ι` and the left unitor. -/
private theorem app_eq_of_eq_comp {C D : Type*} [Category C] [Category D]
    {F G : D ⥤ C} {I : D ⥤ D} {β : G ⟶ I ⋙ F} {ι : I ⟶ 𝟭 D} {γ : G ⟶ F}
    (hγ : γ = β ≫ Functor.whiskerRight ι F ≫ (Functor.leftUnitor F).hom) (Y : D) :
    γ.app Y = β.app Y ≫ F.map (ι.app Y) ≫ 𝟙 (F.obj Y) := by
  subst hγ
  rfl

end Adjunction

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Check pasting with the derived functors and the square comparisons as parameters. -/
local elab "exact_base_change_paste " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let value ← elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← Langlands.Tactic.applyWithOpaque #[``CategoryTheory.Functor.leftDerivedFunctor,
    ``CategoryTheory.Functor.rightDerivedFunctor,
    ``AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp,
    ``AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    ``AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    ``AlgebraicGeometry.ProEtale.CondensedRing.baseChangeMap,
    ``AlgebraicGeometry.ProEtale.CondensedRing.baseChangeMap_eq_exchangeRight,
    ``AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison_paste] value
    (← g.getType)
  g.assign proof
  replaceMainGoal []

set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

set_option maxHeartbeats 500000 in
/-- Base change pastes horizontally through the composition isomorphisms of pullbacks. -/
theorem baseChangeMap_app_paste
    {X Y X' Y' X'' Y'' : Scheme.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'} {p'' : X'' ⟶ Y''}
    {g : Y' ⟶ Y} {u₁ : X' ⟶ X} {h : Y'' ⟶ Y'} {u₂ : X'' ⟶ X'}
    (s₁ : CommSq u₁ p' p g) (s₂ : CommSq u₂ p'' p' h)
    (s : CommSq (u₂ ≫ u₁) p'' p (h ≫ g)) (K : 𝔻(X)) :
    (leftDerivedUpperStarComp Λ h g).hom.app (R((p)_*⟦Λ⟧).obj K) ≫
        L((h)^*⟦Λ⟧).map ((baseChangeMap Λ s₁).app K) ≫
        (baseChangeMap Λ s₂).app (L((u₁)^*⟦Λ⟧).obj K) =
      (baseChangeMap Λ s).app K ≫
        R((p'')_*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ u₂ u₁).hom.app K) := by
  exact_base_change_paste baseChange_app_paste_of_eq_exchangeRight
    (G := L((h ≫ g)^*⟦Λ⟧)) (G' := L((u₂ ≫ u₁)^*⟦Λ⟧))
    (G₁ := L((g)^*⟦Λ⟧)) (G₁' := L((u₁)^*⟦Λ⟧))
    (G₂ := L((h)^*⟦Λ⟧)) (G₂' := L((u₂)^*⟦Λ⟧))
    (derivedUpperStarLowerStarAdjunction Λ p) (derivedUpperStarLowerStarAdjunction Λ p')
    (derivedUpperStarLowerStarAdjunction Λ p'') (pullbackSquareComparison Λ s₁)
    (pullbackSquareComparison Λ s₂) (pullbackSquareComparison Λ s)
    (leftDerivedUpperStarComp Λ h g) (leftDerivedUpperStarComp Λ u₂ u₁) _ _ _
    (baseChangeMap_eq_exchangeRight Λ s₁) (baseChangeMap_eq_exchangeRight Λ s₂)
    (baseChangeMap_eq_exchangeRight Λ s)
    (pullbackSquareComparison_paste Λ s₁ s₂ s) K

/-- Pasting of derived base change maps with identified outer horizontal edges. -/
theorem baseChangeMap_app_paste_hom_of_eq
    {X Y X' Y' X'' Y'' : Scheme.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'} {p'' : X'' ⟶ Y''}
    {g : Y' ⟶ Y} {u₁ : X' ⟶ X} {h : Y'' ⟶ Y'} {u₂ : X'' ⟶ X'}
    {v : X'' ⟶ X} {b : Y'' ⟶ Y}
    (s₁ : CommSq u₁ p' p g) (s₂ : CommSq u₂ p'' p' h) (s : CommSq v p'' p b)
    (hv : u₂ ≫ u₁ = v) (hb : h ≫ g = b) (K : 𝔻(X)) :
    (leftDerivedUpperStarCompOfEq Λ hb).hom.app (R((p)_*⟦Λ⟧).obj K) ≫
        L((h)^*⟦Λ⟧).map ((baseChangeMap Λ s₁).app K) ≫
        (baseChangeMap Λ s₂).app (L((u₁)^*⟦Λ⟧).obj K) =
      (baseChangeMap Λ s).app K ≫
        R((p'')_*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hv).hom.app K) := by
  subst v b
  unfold leftDerivedUpperStarCompOfEq
  exact baseChangeMap_app_paste Λ s₁ s₂ s K

/-- In the pullback compositor for `𝟙 ≫ v = v`, the pullback unitor cancels the compositor. -/
theorem leftDerivedUpperStarCompOfEq_id_comp_app
    {X Y : Scheme.{u}} (v : X ⟶ Y) (K : 𝔻(Y)) :
    (leftDerivedUpperStarCompOfEq Λ (Category.id_comp v)).hom.app K ≫
      (leftDerivedUpperStarId Λ X).hom.app (L((v)^*⟦Λ⟧).obj K) = 𝟙 _ := by
  rw [leftDerivedUpperStarCompOfEq_hom_app_eqToHom, Category.assoc,
    leftDerivedUpperStarComp_id_left_app, eqToHom_trans, eqToHom_refl]

set_option maxHeartbeats 250000 in
/-- Base change along a factorization after removing the identity pullback. -/
theorem closedBaseChange_app_eq_compositor_counit
    {X Y Z : Scheme.{u}} {g : X ⟶ Y} {h : Y ⟶ Z} {q : X ⟶ Z}
    (w : g ≫ h = q) (N : 𝔻(X)) :
    (closedBaseChange Λ w).app N =
      L((h)^*⟦Λ⟧).map (eqToHom (congrArg (fun m => R((m)_*⟦Λ⟧).obj N) w.symm)) ≫
      L((h)^*⟦Λ⟧).map ((rightDerivedLowerStarComp Λ g h).inv.app N) ≫
      (derivedUpperStarLowerStarAdjunction Λ h).counit.app (R((g)_*⟦Λ⟧).obj N) := by
  subst q
  rw [eqToHom_refl]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact eq_map_comp_counit_of_mate (derivedUpperStarLowerStarAdjunction Λ g)
    (derivedUpperStarLowerStarAdjunction Λ h) (derivedUpperStarLowerStarAdjunction Λ (g ≫ h))
    (leftDerivedUpperStarComp Λ g h) N ((closedBaseChange Λ rfl).app N)
    (map_closedBaseChange_app_comp_counit Λ rfl N)

/-- `closedBaseChange` is the base change map of the square with an identity on the source,
followed by the pullback unitor. -/
theorem closedBaseChange_eq_comp
    {B C P : Scheme.{u}} {g : B ⟶ C} {h : C ⟶ P} {hg : B ⟶ P} (w : g ≫ h = hg)
    (t : CommSq (𝟙 B) g hg h) :
    closedBaseChange Λ w = baseChangeMap Λ t ≫
      Functor.whiskerRight (leftDerivedUpperStarId Λ B).hom R((g)_*⟦Λ⟧) ≫
        (Functor.leftUnitor _).hom :=
  rfl

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Check the formal factorization argument with the derived functors, the base change maps and
the compositors as parameters. -/
local elab "exact_through_factorization " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let value ← Term.elabTermEnsuringType e (← g.getType)
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← Langlands.Tactic.applyWithOpaque #[``CategoryTheory.Functor.leftDerivedFunctor,
    ``CategoryTheory.Functor.rightDerivedFunctor,
    ``AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp,
    ``AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    ``AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarId,
    ``AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    ``AlgebraicGeometry.ProEtale.CondensedRing.baseChangeMap,
    ``AlgebraicGeometry.ProEtale.CondensedRing.closedBaseChange,
    ``Langlands.Henniart.Laumon.baseChangeMap_app_paste,
    ``Langlands.Henniart.Laumon.baseChangeMap_app_paste_hom_of_eq,
    ``Langlands.Henniart.Laumon.leftDerivedUpperStarCompOfEq_id_comp_app,
    ``Langlands.Henniart.Laumon.closedBaseChange_eq_comp] value (← g.getType)
  g.assign proof
  replaceMainGoal []

set_option maxHeartbeats 300000 in
/-- A base change computed by two inverse images also factors through the single base change
over an intermediate target, followed by the exchange of the factorization square. -/
theorem baseChangeMap_app_through_factorization
    {X Y X' Y' X'' Y'' Z : Scheme.{u}}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} {c : X'' ⟶ Y''}
    {g : Y' ⟶ Y} {u₁ : X' ⟶ X} {d : Y'' ⟶ Y'} {u₂ : X'' ⟶ X'}
    {q : X'' ⟶ Z} {e : Y'' ⟶ Z} {b : Z ⟶ Y}
    (s₁ : CommSq u₁ p' p g) (s₂ : CommSq u₂ c p' d)
    (s : CommSq (u₂ ≫ u₁) q p b) (hq : c ≫ e = q) (hb : e ≫ b = d ≫ g)
    (K : 𝔻(X)) :
    (leftDerivedUpperStarComp Λ d g).inv.app (R((p)_*⟦Λ⟧).obj K) ≫
      (leftDerivedUpperStarCompOfEq Λ hb).hom.app (R((p)_*⟦Λ⟧).obj K) ≫
      L((e)^*⟦Λ⟧).map ((baseChangeMap Λ s).app K) ≫
      (closedBaseChange Λ hq).app (L((u₂ ≫ u₁)^*⟦Λ⟧).obj K) ≫
      R((c)_*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ u₂ u₁).hom.app K) =
    L((d)^*⟦Λ⟧).map ((baseChangeMap Λ s₁).app K) ≫
      (baseChangeMap Λ s₂).app (L((u₁)^*⟦Λ⟧).obj K) := by
  have o : CommSq (u₂ ≫ u₁) c p (d ≫ g) :=
    ⟨by rw [Category.assoc, s₁.w, ← Category.assoc, s₂.w, Category.assoc]⟩
  have t : CommSq (𝟙 X'') c q e := ⟨by rw [Category.id_comp, hq]⟩
  exact_through_factorization through_factorization_aux R((c)_*⟦Λ⟧)
    ((leftDerivedUpperStarComp Λ d g).inv_hom_id_app (R((p)_*⟦Λ⟧).obj K))
    (baseChangeMap_app_paste Λ s₁ s₂ o K)
    (baseChangeMap_app_paste_hom_of_eq Λ s t o (Category.id_comp (u₂ ≫ u₁)) hb K)
    (leftDerivedUpperStarCompOfEq_id_comp_app Λ (u₂ ≫ u₁) K)
    (app_eq_of_eq_comp (closedBaseChange_eq_comp Λ hq t) (L((u₂ ≫ u₁)^*⟦Λ⟧).obj K))

end Langlands.Henniart.Laumon
