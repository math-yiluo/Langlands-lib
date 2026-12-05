import Langlands.Correspondence.Laumon.LocalFourierBaseChange
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisStalk
import Langlands.Correspondence.Laumon.StrictTargetTraitUnit
import Langlands.Tactic.ExactModProofsLenient
import Langlands.Tactic.AbstractDefinitionalEquality

/-!
# Laws of the transport of stalks along endomorphisms of the special fibre

`specialStalkTransport` transports the coefficient complex of the stalk of a complex `C` on the
strict special fibre at a point `x` along an endomorphism `s` of the special fibre, a map
`m : L s^* C ⟶ C'` and an endomorphism `e` of the point with `x ≫ s = e ≫ x`. This module proves:

* the transport is the image under the derived coefficient sections of the adjoint of the
  pullback comparison of the square `x ≫ s = e ≫ x` followed by `Lx^* m`
  (`specialStalkTransport_eq`);
* the composition law: the composite of the transports along `(s₁, m₁, e₁)` and `(s₂, m₂, e₂)` is
  the transport along `s₂ ≫ s₁`, the composite `L(s₂ ≫ s₁)^* C₀ ≅ Ls₂^* Ls₁^* C₀ ⟶ Ls₂^* C₁ ⟶ C₂`
  and `e₂ ≫ e₁` (`specialStalkTransport_comp`);
* the transport is an isomorphism when `e` and `m` are (`isIso_specialStalkTransport`).

The composition law is proved for abstract adjunctions and families of functors
(`transport_comp_three`, `homEquiv_comp_three`), as the module `NearbyCyclesGaloisStalk` proves the
composition law of the stalk action of a single complex.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

open Lean Meta Elab Tactic in
/-- Replace every `let` expression in the goal by its body with the value substituted. -/
local elab "inline_lets" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← Langlands.Tactic.inlineLocalDefinitions (← g.getType)
  replaceMainGoal [← g.replaceTargetDefEq t]

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

variable {C D E : Type*} [Category C] [Category D] [Category E]

/-- The composition law of semilinear transports `θ_K ≫ Lx(m)` between three objects, from the
pasting law `hp` of the comparisons `θ`. -/
theorem transport_comp_three {Lx : C ⥤ D} {LT₁ LT₂ LT₁₂ : D ⥤ D} {Ls₁ Ls₂ Ls₁₂ : C ⥤ C}
    (θ₁ : Lx ⋙ LT₁ ≅ Ls₁ ⋙ Lx) (θ₂ : Lx ⋙ LT₂ ≅ Ls₂ ⋙ Lx) (θ₁₂ : Lx ⋙ LT₁₂ ≅ Ls₁₂ ⋙ Lx)
    (cT : LT₁₂ ≅ LT₁ ⋙ LT₂) (cs : Ls₁₂ ≅ Ls₁ ⋙ Ls₂) {K₀ K₁ K₂ : C}
    (m₁ : Ls₁.obj K₀ ⟶ K₁) (m₂ : Ls₂.obj K₁ ⟶ K₂)
    (hp : cT.hom.app (Lx.obj K₀) ≫ LT₂.map (θ₁.hom.app K₀) ≫ θ₂.hom.app (Ls₁.obj K₀) =
      θ₁₂.hom.app K₀ ≫ Lx.map (cs.hom.app K₀)) :
    θ₁₂.hom.app K₀ ≫ Lx.map (cs.hom.app K₀ ≫ Ls₂.map m₁ ≫ m₂) =
      cT.hom.app (Lx.obj K₀) ≫ LT₂.map (θ₁.hom.app K₀ ≫ Lx.map m₁) ≫
        θ₂.hom.app K₁ ≫ Lx.map m₂ := by
  have hn := θ₂.hom.naturality m₁
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, reassoc_of% hp]

/-- The adjoint of a composite of semilinear maps between three objects, through the counit. -/
theorem homEquiv_comp_three {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {LT₁ LT₂ LT₁₂ : D ⥤ D}
    (cT₁ : F ⟶ F ⋙ LT₁) (cT₂ : F ⟶ F ⋙ LT₂) (cT₁₂ : F ⟶ F ⋙ LT₁₂) (ce : LT₁₂ ⟶ LT₁ ⋙ LT₂)
    {St₀ St₁ St₂ : D}
    (h : cT₁₂.app (G.obj St₀) ≫ ce.app (F.obj (G.obj St₀)) =
      cT₂.app (G.obj St₀) ≫ LT₂.map (cT₁.app (G.obj St₀)))
    (tr₁ : LT₁.obj St₀ ⟶ St₁) (tr₂ : LT₂.obj St₁ ⟶ St₂) :
    adj.homEquiv _ _ (cT₁₂.app (G.obj St₀) ≫ LT₁₂.map (adj.counit.app St₀) ≫ ce.app St₀ ≫
        LT₂.map tr₁ ≫ tr₂) =
      adj.homEquiv _ _ (cT₁.app (G.obj St₀) ≫ LT₁.map (adj.counit.app St₀) ≫ tr₁) ≫
        adj.homEquiv _ _ (cT₂.app (G.obj St₁) ≫ LT₂.map (adj.counit.app St₁) ≫ tr₂) := by
  rw [← Adjunction.homEquiv_naturality_left]
  congr 1
  have key : F.map (adj.homEquiv _ _ (cT₁.app (G.obj St₀) ≫ LT₁.map (adj.counit.app St₀) ≫
      tr₁)) ≫ adj.counit.app St₁ = cT₁.app (G.obj St₀) ≫ LT₁.map (adj.counit.app St₀) ≫ tr₁ := by
    have := adj.homEquiv_counit (g := adj.homEquiv _ _
      (cT₁.app (G.obj St₀) ≫ LT₁.map (adj.counit.app St₀) ≫ tr₁))
    rwa [Equiv.symm_apply_apply, eq_comm] at this
  have h1 := cT₂.naturality
    (adj.homEquiv _ _ (cT₁.app (G.obj St₀) ≫ LT₁.map (adj.counit.app St₀) ≫ tr₁))
  have h2 := ce.naturality (adj.counit.app St₀)
  simp only [Functor.comp_map] at h1 h2
  rw [reassoc_of% h1, ← LT₂.map_comp_assoc, key, reassoc_of% h2, reassoc_of% h]
  simp only [Functor.map_comp, Category.assoc]

/-- The image under `R` of the composite law `homEquiv_comp_three`, for transports `tr₁₂` equal to
the composite of `tr₁` and `tr₂`. -/
theorem map_homEquiv_comp_three {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (R : C ⥤ E)
    {LT₁ LT₂ LT₁₂ : D ⥤ D} (cT₁ : F ≅ F ⋙ LT₁) (cT₂ : F ≅ F ⋙ LT₂) (cT₁₂ : F ≅ F ⋙ LT₁₂)
    (ce : LT₁₂ ≅ LT₁ ⋙ LT₂) {St₀ St₁ St₂ : D}
    (tr₁ : LT₁.obj St₀ ⟶ St₁) (tr₂ : LT₂.obj St₁ ⟶ St₂) (tr₁₂ : LT₁₂.obj St₀ ⟶ St₂)
    (hT : tr₁₂ = ce.hom.app St₀ ≫ LT₂.map tr₁ ≫ tr₂)
    (h : cT₁₂.hom.app (G.obj St₀) ≫ ce.hom.app (F.obj (G.obj St₀)) =
      cT₂.hom.app (G.obj St₀) ≫ LT₂.map (cT₁.hom.app (G.obj St₀))) :
    R.map (adj.homEquiv _ _ (cT₁₂.hom.app (G.obj St₀) ≫ LT₁₂.map (adj.counit.app St₀) ≫ tr₁₂)) =
      R.map (adj.homEquiv _ _ (cT₁.hom.app (G.obj St₀) ≫ LT₁.map (adj.counit.app St₀) ≫ tr₁)) ≫
        R.map (adj.homEquiv _ _
          (cT₂.hom.app (G.obj St₁) ≫ LT₂.map (adj.counit.app St₁) ≫ tr₂)) := by
  subst hT
  rw [← R.map_comp]
  exact congrArg R.map (homEquiv_comp_three adj cT₁.hom cT₂.hom cT₁₂.hom ce.hom h tr₁ tr₂)

/-- The adjoint of a semilinear map `cT_{G St} ≫ LT(ε_St) ≫ tr` through the counit is an
isomorphism when `LT` is fully faithful, `cT` is an isomorphism and `tr` is an isomorphism. -/
theorem isIso_homEquiv_comp_counit {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {LT : D ⥤ D}
    [LT.Full] [LT.Faithful] (cT : F ≅ F ⋙ LT) {St St' : D} (tr : LT.obj St ⟶ St') [IsIso tr] :
    IsIso (adj.homEquiv _ _ (cT.hom.app (G.obj St) ≫ LT.map (adj.counit.app St) ≫ tr)) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro T
  have hf : (fun x : T ⟶ G.obj St =>
      x ≫ adj.homEquiv _ _ (cT.hom.app (G.obj St) ≫ LT.map (adj.counit.app St) ≫ tr)) =
      (adj.homEquiv T St') ∘ (fun v => cT.hom.app T ≫ v ≫ tr) ∘
        (LT.map : (F.obj T ⟶ St) → (LT.obj (F.obj T) ⟶ LT.obj St)) ∘ (adj.homEquiv T St).symm := by
    funext x
    simp only [Function.comp_apply]
    rw [← Adjunction.homEquiv_naturality_left]
    congr 1
    have hn := cT.hom.naturality x
    simp only [Functor.comp_map] at hn
    rw [reassoc_of% hn, Adjunction.homEquiv_counit, LT.map_comp, Category.assoc]
  rw [hf]
  refine (adj.homEquiv T St').bijective.comp (Function.Bijective.comp ?_
    (((Functor.FullyFaithful.ofFullyFaithful LT).map_bijective _ _).comp
      (adj.homEquiv T St).symm.bijective))
  constructor
  · intro v w hvw
    exact (cancel_mono tr).1 ((cancel_epi (cT.hom.app T)).1 hvw)
  · intro w
    exact ⟨inv (cT.hom.app T) ≫ w ≫ inv tr, by simp⟩

end Abstract

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))

/-- The pullback comparison of the square `x ≫ s = e ≫ x` followed by `Lx^* m` is the composite
`Le^* Lx^* C ≅ L(e ≫ x)^* C = L(x ≫ s)^* C ≅ Lx^* Ls^* C ⟶ Lx^* C'`. -/
theorem pullbackSquareComparison_hom_app_comp_map_eq {Y Z : Scheme.{u}} (s : Y ⟶ Y)
    {C C' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))}
    (m : L((s)^*⟦Λ⟧).obj C ⟶ C') (x : Z ⟶ Y) (e : Z ⟶ Z) (hx : x ≫ s = e ≫ x) :
    (pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C ≫ L((x)^*⟦Λ⟧).map m =
      (leftDerivedUpperStarComp Λ e x).inv.app C ≫
        eqToHom (congrArg (fun y : Z ⟶ Y => (L((y)^*⟦Λ⟧)).obj C) hx.symm) ≫
        (leftDerivedUpperStarComp Λ x s).hom.app C ≫ L((x)^*⟦Λ⟧).map m := by
  rw [pullbackSquareComparison_hom_app]
  simp only [Category.assoc]

/-- The body of the transport of stalks, for an arbitrary scheme `Y` and point `x : Z ⟶ Y`, is the
image under the derived coefficient sections of the adjoint of the pullback comparison of the
square `x ≫ s = e ≫ x` followed by `Lx^* m`. -/
theorem stalkTransport_eq_aux {Y Z : Scheme.{u}} (s : Y ⟶ Y)
    {C C' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))}
    (m : L((s)^*⟦Λ⟧).obj C ⟶ C') (x : Z ⟶ Y) (e : Z ⟶ Z) (hx : x ≫ s = e ≫ x) :
    @Eq ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
          (R((toSpecZ Z)_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) ⟶
        (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
          (R((toSpecZ Z)_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C')))
      ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Z)).homEquiv _ _
          ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (e))).hom.app
              (R((toSpecZ Z)_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) ≫
            L((e)^*⟦Λ⟧).map
              ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Z)).counit.app
                (L((x)^*⟦Λ⟧).obj C)) ≫
            ((leftDerivedUpperStarComp Λ (e) x).inv.app _ ≫
              eqToHom (congrArg
                (fun y : Z ⟶ Y => (L((y)^*⟦Λ⟧)).obj C)
                hx.symm) ≫
              (leftDerivedUpperStarComp Λ x s).hom.app _ ≫ L((x)^*⟦Λ⟧).map m :
              L((e)^*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C) ⟶ L((x)^*⟦Λ⟧).obj C'))))
      ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Z)).homEquiv _ _
          ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e)).hom.app
              (R((toSpecZ Z)_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) ≫
            L((e)^*⟦Λ⟧).map
              ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ Z)).counit.app
                (L((x)^*⟦Λ⟧).obj C)) ≫
            (pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C ≫ L((x)^*⟦Λ⟧).map m))) := by
  have h := pullbackSquareComparison_hom_app_comp_map_eq Λ s m x e hx
  rw [h]

set_option maxHeartbeats 1000000 in
/-- The transport of stalks is the image under the derived coefficient sections of the adjoint of
the pullback comparison of the square `x ≫ s = e ≫ x` followed by `Lx^* m`. -/
theorem specialStalkTransport_eq
    (s : strictChartSpecial (endStrictRingHom k) f ⟶ strictChartSpecial (endStrictRingHom k) f)
    {C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f)))}
    (m : L((s)^*⟦Λ⟧).obj C ⟶ C')
    {F : Type u} {_ : CommRing F} (x : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f)
    (e : Spec (.of F) ⟶ Spec (.of F)) (hx : x ≫ s = e ≫ x) :
    specialStalkTransport Λ f s m x e hx =
      (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
          ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e)).hom.app
              (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C)) ≫
            L((e)^*⟦Λ⟧).map
              ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
                (L((x)^*⟦Λ⟧).obj C)) ≫
            (pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C ≫ L((x)^*⟦Λ⟧).map m)) := by
  delta specialStalkTransport pointStalkComplex
  inline_lets
  exact_mod_proofs_lenient stalkTransport_eq_aux Λ s m x e hx

set_option maxHeartbeats 400000 in
/-- **The composition law of the transport of stalks.** For `s₂ ≫ s₁ = s₁₂` and
`e₂ ≫ e₁ = e₁₂`, the transport along `s₁₂`, the composite
`L(s₁₂)^* C₀ ≅ Ls₂^* Ls₁^* C₀ ⟶ Ls₂^* C₁ ⟶ C₂` and `e₁₂` is the composite of the transports along
`(s₁, m₁, e₁)` and `(s₂, m₂, e₂)`. -/
theorem specialStalkTransport_comp
    (s₁ s₂ s₁₂ :
      strictChartSpecial (endStrictRingHom k) f ⟶ strictChartSpecial (endStrictRingHom k) f)
    {C₀ C₁ C₂ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f)))}
    (m₁ : L((s₁)^*⟦Λ⟧).obj C₀ ⟶ C₁) (m₂ : L((s₂)^*⟦Λ⟧).obj C₁ ⟶ C₂)
    {F : Type u} {_ : CommRing F} (x : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f)
    (e₁ e₂ e₁₂ : Spec (.of F) ⟶ Spec (.of F)) (hx₁ : x ≫ s₁ = e₁ ≫ x) (hx₂ : x ≫ s₂ = e₂ ≫ x)
    (hx₁₂ : x ≫ s₁₂ = e₁₂ ≫ x) (hs : s₂ ≫ s₁ = s₁₂) (he : e₂ ≫ e₁ = e₁₂) :
    specialStalkTransport Λ f s₁₂
        ((leftDerivedUpperStarCompOfEq Λ hs).hom.app C₀ ≫ L((s₂)^*⟦Λ⟧).map m₁ ≫ m₂) x e₁₂ hx₁₂ =
      specialStalkTransport Λ f s₁ m₁ x e₁ hx₁ ≫ specialStalkTransport Λ f s₂ m₂ x e₂ hx₂ := by
  have h₁₂ := specialStalkTransport_eq Λ f s₁₂
    ((leftDerivedUpperStarCompOfEq Λ hs).hom.app C₀ ≫ L((s₂)^*⟦Λ⟧).map m₁ ≫ m₂) x e₁₂ hx₁₂
  have h₁ := specialStalkTransport_eq Λ f s₁ m₁ x e₁ hx₁
  have h₂ := specialStalkTransport_eq Λ f s₂ m₂ x e₂ hx₂
  have key := map_homEquiv_comp_three
    (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F))))
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e₁))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e₂))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e₁₂))
    (leftDerivedUpperStarCompOfEq Λ he)
    ((pullbackSquareComparison Λ (CommSq.mk hx₁)).hom.app C₀ ≫ L((x)^*⟦Λ⟧).map m₁)
    ((pullbackSquareComparison Λ (CommSq.mk hx₂)).hom.app C₁ ≫ L((x)^*⟦Λ⟧).map m₂)
    ((pullbackSquareComparison Λ (CommSq.mk hx₁₂)).hom.app C₀ ≫ L((x)^*⟦Λ⟧).map
      ((leftDerivedUpperStarCompOfEq Λ hs).hom.app C₀ ≫ L((s₂)^*⟦Λ⟧).map m₁ ≫ m₂))
    (transport_comp_three (pullbackSquareComparison Λ (CommSq.mk hx₁))
      (pullbackSquareComparison Λ (CommSq.mk hx₂)) (pullbackSquareComparison Λ (CommSq.mk hx₁₂))
      (leftDerivedUpperStarCompOfEq Λ he) (leftDerivedUpperStarCompOfEq Λ hs) m₁ m₂
      (pullbackSquareComparison_hom_app_paste_of_eq Λ (CommSq.mk hx₂) (CommSq.mk hx₁) he hs
        (CommSq.mk hx₁₂) C₀))
    (leftDerivedUpperStarCompOfEq_hom_app_assoc' Λ he (comp_toSpecZ e₁) (comp_toSpecZ e₁₂)
      (comp_toSpecZ e₂) _)
  exact h₁₂.trans (key.trans (congrArg₂ (· ≫ ·) h₁.symm h₂.symm))

set_option maxHeartbeats 400000 in
/-- The transport of stalks along an isomorphism `e` of the point and an isomorphism `m` is an
isomorphism. -/
theorem isIso_specialStalkTransport
    (s : strictChartSpecial (endStrictRingHom k) f ⟶ strictChartSpecial (endStrictRingHom k) f)
    {C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f)))}
    (m : L((s)^*⟦Λ⟧).obj C ⟶ C') [IsIso m]
    {F : Type u} {_ : CommRing F} (x : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f)
    (e : Spec (.of F) ⟶ Spec (.of F)) [IsIso e] (hx : x ≫ s = e ≫ x) :
    IsIso (specialStalkTransport Λ f s m x e hx) := by
  rw [specialStalkTransport_eq]
  have : L((e)^*⟦Λ⟧).IsEquivalence :=
    (leftDerivedUpperStarEquivalenceOfIsIso Λ e).isEquivalence_functor
  have := isIso_homEquiv_comp_counit (derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F))))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e))
    ((pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C ≫ L((x)^*⟦Λ⟧).map m)
  infer_instance

end Langlands.Henniart.Laumon
