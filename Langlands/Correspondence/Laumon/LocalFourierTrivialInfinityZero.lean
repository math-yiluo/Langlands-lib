import Langlands.Correspondence.Laumon.LocalFourierKummerInfinityZero
import Langlands.Correspondence.Laumon.VanishingStalkFromSpecial
import Langlands.Correspondence.Laumon.TraitClosedPullbackSpecialization
import Langlands.Correspondence.Laumon.TraitSpecializationLocalization
import Langlands.Correspondence.Laumon.TraitSectionsRestriction
import Langlands.Correspondence.Laumon.NearbyBaseLineTwistLemmas
import Langlands.Correspondence.Laumon.NearbySpecializationProof
import Langlands.Correspondence.Laumon.FourierConstantFiniteNearby
import Langlands.Correspondence.Laumon.LocalFourierTrivialInfinityVanishing
import Langlands.Correspondence.Laumon.ArithmeticFourierConstantFibre
import Langlands.Correspondence.Laumon.LocalFourierKernelBaseLineProof

/-!
# The local Fourier transform `F^(∞,0')` of the trivial line

Laumon's Proposition (2.5.3.1)(i) computes `F^(∞,0')(𝟙) ≅ E(-1)`, where `E(-1)` is the Tate twist
on the punctured trait at `0'`. This module proves this identification of the degree-one nearby
stalk defining `F^(∞,0')` with its arithmetic action, conditionally on Laumon's Lemme (2.4.2.1)
(`LocalFourierChartComparisonStatement`) and Proposition (2.3.2.1)
(`FourierFiniteVanishingCyclesStatement`).

The global input is the shifted constant line `𝟙[1]`, whose restriction to the punctured trait at
`∞` is the trivial line shifted by one. By the `(∞,0')` transfer, the nearby stalk is the degree
`-1` stalk at `0'` of the vanishing cycles of the pullback `B` of its Fourier transform to the
trait at `0'`. The transform is supported at the origin, so the nearby cycles of `B` vanish and
the vanishing cycles are the shifted special fibre. The special fibre of `B` is compared with the
nearby cycles of the complex `Lb^* Li^* B` pulled back from the closed point, through the
specialization arrow `Lb^* Li^* B ⟶ B` of the trait and the specialization map of
`Lb^* Li^* B`, which is invertible since `Li^* B` is bounded constructible. The generic
restriction of `Lb^* Li^* B` is the Tate twist `E(-1)`, because the fibre at the origin of the
transform of `𝟙[1]` is `E(-1)`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic in
/-- `generalize_closed_app c => x hx` replaces the first closed application `t` of the constant
`c` occurring in the goal by a new variable `x`, adding the hypothesis `hx : t = x`; the proof
term is `(fun key => key t rfl) p`, so that the kernel checks the rest with `x` in place of `t`.
-/
local elab "generalize_closed_app " c:ident " => " x:ident hx:ident : tactic => withMainContext do
  let declName ← realizeGlobalConstNoOverloadWithInfo c
  let g ← getMainGoal
  let tag ← g.getTag
  let tgt := (← instantiateMVars (← g.getType)).headBeta
  let some t := tgt.find? (fun e => e.isAppOf declName && !e.hasLooseBVars)
    | throwError "generalize_closed_app: no closed application of {declName} in the goal"
  let α ← inferType t
  let keyTy ← withLocalDeclD x.getId α fun xv => do
    let tgt' := tgt.replace (fun e => if e == t then some xv else none)
    withLocalDeclD hx.getId (← mkEq t xv) fun hxv => mkForallFVars #[xv, hxv] tgt'
  let gNew ← mkFreshExprSyntheticOpaqueMVar keyTy tag
  let key := Expr.lam `key keyTy (mkApp2 (.bvar 0) t (← mkEqRefl t)) .default
  g.assign (mkApp key gNew)
  let (_, g') ← gNew.mvarId!.introN 2 [x.getId, hx.getId]
  replaceMainGoal [g']

namespace Langlands.Henniart.Laumon

section Abstract

/-- Naturality of a composite `π_{P B} ≫ I(ε_B) : S(I(P B)) ⟶ I(P B)` built from natural
transformations `π : I ⋙ S ⟶ G ⋙ I` and `ε : P ⋙ G ⟶ P`. -/
theorem comp_app_naturality_aux {𝒜 𝒳 𝒮 : Type*} [Category 𝒜] [Category 𝒳] [Category 𝒮]
    (P : 𝒜 ⥤ 𝒳) (G : 𝒳 ⥤ 𝒳) (I : 𝒳 ⥤ 𝒮) (S : 𝒮 ⥤ 𝒮) (π : I ⋙ S ⟶ G ⋙ I)
    (ε : P ⋙ G ⟶ P) {B B' : 𝒜} (g : B ⟶ B') :
    (π.app (P.obj B) ≫ I.map (ε.app B)) ≫ I.map (P.map g) =
      S.map (I.map (P.map g)) ≫ π.app (P.obj B') ≫ I.map (ε.app B') := by
  have h₁ := ε.naturality g
  have h₂ := π.naturality (P.map g)
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  rw [Category.assoc, ← I.map_comp, ← h₁, I.map_comp, ← Category.assoc, ← h₂, Category.assoc]

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- **Naturality of the special-fibre action.** For a map `g : B ⟶ B'` of complexes on the
chart, the restriction `Li^* Lp^* g` to the strict special fibre intertwines the actions of `σ`
on the special fibres of `B` and `B'`. -/
theorem specialFibreAction_naturality
    {B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))} (g : B ⟶ B')
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    specialFibreAction Λ f B σ hσ ≫
        L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map (L((strictChartProjection ι f)^*⟦Λ⟧).map g) =
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
          (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map (L((strictChartProjection ι f)^*⟦Λ⟧).map g)) ≫
        specialFibreAction Λ f B' σ hσ := by
  delta specialFibreAction
  generalize_closed_app leftDerivedUpperStarCompOfEq => ε hε
  generalize_closed_app pullbackSquareComparison => π hπ
  exact comp_app_naturality_aux _ _ _ _ π.hom ε.inv g

/-- **Equivariance of the specialization map.** The specialization map
`Li^* B^nr ⟶ Ψ(B)` intertwines the action of `σ` on the special fibre with its action on the
nearby cycles. -/
theorem specialFibreAction_comp_nearbySpecialization
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    specialFibreAction Λ f B σ hσ ≫ nearbySpecialization Λ f B =
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (nearbySpecialization Λ f B) ≫
        nearbyCyclesAction Λ f B σ hσ := by
  rw [nearbySpecialization_nearbyCyclesAction]
  delta specialFibreAction
  generalize_closed_app leftDerivedUpperStarCompOfEq => ε hε
  generalize_closed_app pullbackSquareComparison => π₁ hπ₁
  generalize_closed_app pullbackSquareComparison => π₂ hπ₂
  have e₁₂ : π₁ = π₂ := hπ₁.symm.trans hπ₂
  subst e₁₂
  exact Category.assoc _ _ _

/-- The shift `shiftedSemilinear U Y a` of a semilinear map is the composite of the shift
comparison of `U` with the shift of `a`. -/
theorem shiftedSemilinear_eq_comp {𝒞 : Type*} [Category* 𝒞] [HasShift 𝒞 ℤ] (U : 𝒞 ⥤ 𝒞)
    [U.CommShift ℤ] (Y : 𝒞) (a : U.obj Y ⟶ Y) :
    shiftedSemilinear U Y a =
      (U.commShiftIso (1 : ℤ)).hom.app Y ≫ (shiftFunctor 𝒞 (1 : ℤ)).map a :=
  rfl

/-- A functor applied to a shifted isomorphism gives an isomorphism. -/
theorem isIso_map_shift_map {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [HasShift 𝒞 ℤ]
    (F : 𝒞 ⥤ 𝒟) {Y Y' : 𝒞} (g : Y ⟶ Y') (hg : IsIso g) (n : ℤ) : IsIso (F.map (g⟦n⟧')) := by
  have := hg
  infer_instance

/-- Shifting a map that intertwines two families of semilinear maps gives a map that intertwines
the shifted families. -/
theorem shiftedActionMaps_comp_shift_map
    {C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))}
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (act' : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C' ⟶ C')
    (g : C ⟶ C') (n : ℤ) (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι)
    (w : act σ hσ ≫ g = L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map g ≫ act' σ hσ) :
    shiftedActionMaps Λ C act n σ hσ ≫ g⟦n⟧' =
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (g⟦n⟧') ≫
        shiftedActionMaps Λ C' act' n σ hσ := by
  unfold shiftedActionMaps
  rw [Category.assoc, ← Functor.map_comp, w, Functor.map_comp, ← Category.assoc,
    ← Functor.commShiftIso_hom_naturality, Category.assoc]

end Abstract

section EndChart

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))

/-- The shifted special action `shiftedSpecialTriangleAction` is the shift `shiftedActionMaps`
of the special action. -/
theorem shiftedSpecialTriangleAction_eq_shiftedActionMaps
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k) :
    shiftedSpecialTriangleAction Λ f B σ hσ =
      shiftedActionMaps Λ
        (chartVanishingTriangle Λ f (strictChartPullback Λ (endStrictRingHom k) f B)).obj₁
        (specialTriangleAction Λ f B) 1 σ hσ :=
  (shiftedSemilinear_eq_comp (U := L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧))
      (Y := (chartVanishingTriangle Λ f (strictChartPullback Λ (endStrictRingHom k) f B)).obj₁)
      (a := specialTriangleAction Λ f B σ hσ)).trans
    (by unfold shiftedActionMaps; rfl)

/-- Naturality of the special action `specialTriangleAction` along a map `g : B ⟶ B'`. -/
theorem specialTriangleAction_comp_map
    {B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))} (g : B ⟶ B')
    (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k) :
    specialTriangleAction Λ f B σ hσ ≫
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).map
          (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map g) =
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
          (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).map
            (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map g)) ≫
        specialTriangleAction Λ f B' σ hσ :=
  specialFibreAction_naturality Λ f g σ hσ

/-- The specialization map intertwines the special action `specialTriangleAction` with the
action on the nearby cycles. -/
theorem specialTriangleAction_comp_nearbySpecialization
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k) :
    specialTriangleAction Λ f B σ hσ ≫ nearbySpecialization Λ f B =
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (nearbySpecialization Λ f B) ≫
        nearbyCyclesAction Λ f B σ hσ :=
  specialFibreAction_comp_nearbySpecialization Λ f B σ hσ

end EndChart

section IdentityChart

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing k)))
local notation "ι₀" => endStrictRingHom k

/-- The restriction to the strict special fibre of the identity chart of the specialization
arrow `Lb^* Li^* B ⟶ B` of the trait is invertible: the strict special fibre maps to the trait
through its rational closed point, where the arrow restricts to an isomorphism. -/
theorem isIso_specialPullback_traitSpecializationMap
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing k))))))
    (h : IsIso (traitSectionsRestriction Λ B)) :
    IsIso (L(((traitNearbyModel ι₀ f₀).i)^*⟦Λ⟧).map
      (L((strictChartProjection ι₀ f₀)^*⟦Λ⟧).map (traitSpecializationMap Λ B h))) := by
  have := isIso_closedPullback_traitSpecializationMap Λ B h
  exact (isIso_map_iff_of_iso_comp (leftDerivedUpperStarComp Λ (traitNearbyModel ι₀ f₀).i
      (strictChartProjection ι₀ f₀)) _).1
    ((isIso_map_iff_of_iso_comp (leftDerivedUpperStarCompOfEq Λ
      (traitStrictSpecial_projection k).symm) _).2 inferInstance)

set_option maxHeartbeats 1000000 in
/-- **Vanishing stalk from the special fibre.** On the identity chart of the end trait, let `T`
be an equivariant system of vanishing-cycles maps and `B` a complex with zero nearby cycles. The
degree `n` stalk at the closed point of the vanishing cycles of `B`, with the action of `T`, is
equivariantly isomorphic to the degree `n` stalk of the shifted special fibre of `B`, with the
shifted special action. -/
theorem vanishingStalk_isEquivariantlyIsomorphic_shiftedSpecialStalk
    (T : VanishingCyclesMaps ι₀ f₀) (hT : T.IsEquivariant)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing k))))))
    (hΨ : IsZero (chartNearbyCycles Λ ι₀ f₀ B)) (n : ℤ) :
    IsEquivariantlyIsomorphic
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (rationalPointStalkAction Λ (vanishingCycles Λ (ι := ι₀) f₀ B)
            (T.act Λ B) (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ))
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (rationalPointStalkAction Λ
            ((chartVanishingTriangle Λ f₀ (strictChartPullback Λ ι₀ f₀ B)).obj₁⟦(1 : ℤ)⟧)
            (shiftedActionMaps Λ (chartVanishingTriangle Λ f₀ (strictChartPullback Λ ι₀ f₀ B)).obj₁
              (specialTriangleAction Λ f₀ B) 1)
            (endClosedPoint k) (Category.comp_id _) σ)) :=
  (rationalStalk_isEquivariantlyIsomorphic_congr Λ
      (C := (chartVanishingTriangle Λ f₀ (strictChartPullback Λ ι₀ f₀ B)).obj₃)
      (C' := vanishingCycles Λ (ι := ι₀) f₀ B) rfl (T.act Λ B) (T.act Λ B)
      (fun _ _ => HEq.rfl) (x₀ := endClosedPoint k)
      (x₀' := Spec.map (CommRingCat.ofHom (endResidue k))) rfl
      (Category.comp_id _) (Category.comp_id _) n).symm.trans
    (rationalStalk_isEquivariantlyIsomorphic_of_isIso Λ
      (chartVanishingTriangle Λ f₀ (strictChartPullback Λ ι₀ f₀ B)).obj₃
      ((chartVanishingTriangle Λ f₀ (strictChartPullback Λ ι₀ f₀ B)).obj₁⟦(1 : ℤ)⟧)
      (T.act Λ B)
      (shiftedActionMaps Λ (chartVanishingTriangle Λ f₀ (strictChartPullback Λ ι₀ f₀ B)).obj₁
        (specialTriangleAction Λ f₀ B) 1)
      (chartVanishingTriangle Λ f₀ (strictChartPullback Λ ι₀ f₀ B)).mor₃
      (endClosedPoint k) (Category.comp_id _)
      (isIso_pointMap_vanishingTriangle_mor₃ Λ B
        (rationalStrictChartPoint (f := f₀) (endClosedPoint k) (Category.comp_id _))
        (Functor.map_isZero _ hΨ))
      (fun σ hσ => (vanishingToShiftedSpecial_semilinear Λ B (T.act Λ B) (hT.1 Λ B) σ hσ).trans
        (congrArg (CategoryStruct.comp _)
          (shiftedSpecialTriangleAction_eq_shiftedActionMaps Λ f₀ B σ hσ))) n)

set_option maxHeartbeats 1000000 in
/-- **Special stalk along the specialization arrow.** On the identity chart of the end trait, if
the restriction of sections of `B` to the closed point is invertible, the specialization arrow
`Lb^* Li^* B ⟶ B` identifies the degree `n` stalks at the closed point of the shifted special
fibres of `Lb^* Li^* B` and of `B`, with their shifted special actions. -/
theorem shiftedSpecialStalk_traitClosedPullback_isEquivariantlyIsomorphic
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing k))))))
    (h : IsIso (traitSectionsRestriction Λ B)) (n : ℤ) :
    IsEquivariantlyIsomorphic
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (rationalPointStalkAction Λ
            ((chartVanishingTriangle Λ f₀
              (strictChartPullback Λ ι₀ f₀ (traitClosedPullback Λ B))).obj₁⟦(1 : ℤ)⟧)
            (shiftedActionMaps Λ (chartVanishingTriangle Λ f₀
              (strictChartPullback Λ ι₀ f₀ (traitClosedPullback Λ B))).obj₁
              (specialTriangleAction Λ f₀ (traitClosedPullback Λ B)) 1)
            (endClosedPoint k) (Category.comp_id _) σ))
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (rationalPointStalkAction Λ
            ((chartVanishingTriangle Λ f₀ (strictChartPullback Λ ι₀ f₀ B)).obj₁⟦(1 : ℤ)⟧)
            (shiftedActionMaps Λ (chartVanishingTriangle Λ f₀ (strictChartPullback Λ ι₀ f₀ B)).obj₁
              (specialTriangleAction Λ f₀ B) 1)
            (endClosedPoint k) (Category.comp_id _) σ)) :=
  rationalStalk_isEquivariantlyIsomorphic_of_isIso Λ
    ((chartVanishingTriangle Λ f₀
      (strictChartPullback Λ ι₀ f₀ (traitClosedPullback Λ B))).obj₁⟦(1 : ℤ)⟧)
    ((chartVanishingTriangle Λ f₀ (strictChartPullback Λ ι₀ f₀ B)).obj₁⟦(1 : ℤ)⟧)
    (shiftedActionMaps Λ (chartVanishingTriangle Λ f₀
      (strictChartPullback Λ ι₀ f₀ (traitClosedPullback Λ B))).obj₁
      (specialTriangleAction Λ f₀ (traitClosedPullback Λ B)) 1)
    (shiftedActionMaps Λ (chartVanishingTriangle Λ f₀ (strictChartPullback Λ ι₀ f₀ B)).obj₁
      (specialTriangleAction Λ f₀ B) 1)
    ((L(((traitNearbyModel ι₀ f₀).i)^*⟦Λ⟧).map
      (L((strictChartProjection ι₀ f₀)^*⟦Λ⟧).map (traitSpecializationMap Λ B h))) ⟦(1 : ℤ)⟧')
    (endClosedPoint k) (Category.comp_id _)
    (isIso_map_shift_map _ _ (isIso_specialPullback_traitSpecializationMap k ℓ B h) 1)
    (fun σ hσ => shiftedActionMaps_comp_shift_map Λ f₀ _ _ _ 1 σ hσ
      (specialTriangleAction_comp_map Λ f₀ (traitSpecializationMap Λ B h) σ hσ)) n

variable [Finite k] [Fact (ringChar k ≠ ℓ)]

set_option maxHeartbeats 1000000 in
/-- **Special stalk of a complex pulled back from the closed point.** On the identity chart of
the end trait, let `B` be bounded constructible, and let the generic restriction of
`Lb^* Li^* B` be `C`. The degree `-1` stalk at the closed point of the shifted special fibre of
`Lb^* Li^* B`, with the shifted special action, is equivariantly isomorphic to the generic stalk
of `C`. -/
theorem shiftedSpecialStalk_traitClosedPullback_isEquivariantlyIsomorphic_endGenericStalkAction
    (e : FourierEnd)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing k))))))
    (hB : boundedConstructible (condensedRingObj Λ (Spec (.of (endRing k)))) B)
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (puncturedEnd k e)) Ab.{u + 1})
      (condensedRingObj Λ (puncturedEnd k e))))
    (c : L((puncturedEndToTrait k e)^*⟦Λ⟧).obj (traitClosedPullback Λ B) ≅ C) :
    IsEquivariantlyIsomorphic
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
          (rationalPointStalkAction Λ
            ((chartVanishingTriangle Λ f₀
              (strictChartPullback Λ ι₀ f₀ (traitClosedPullback Λ B))).obj₁⟦(1 : ℤ)⟧)
            (shiftedActionMaps Λ (chartVanishingTriangle Λ f₀
              (strictChartPullback Λ ι₀ f₀ (traitClosedPullback Λ B))).obj₁
              (specialTriangleAction Λ f₀ (traitClosedPullback Λ B)) 1)
            (endClosedPoint k) (Category.comp_id _) σ))
      (endGenericStalkAction k ℓ e C) :=
  (rationalStalk_isEquivariantlyIsomorphic_of_isIso Λ
    ((chartVanishingTriangle Λ f₀
      (strictChartPullback Λ ι₀ f₀ (traitClosedPullback Λ B))).obj₁⟦(1 : ℤ)⟧)
    ((chartNearbyCycles Λ ι₀ f₀ (traitClosedPullback Λ B)) ⟦(1 : ℤ)⟧)
    (shiftedActionMaps Λ (chartVanishingTriangle Λ f₀
      (strictChartPullback Λ ι₀ f₀ (traitClosedPullback Λ B))).obj₁
      (specialTriangleAction Λ f₀ (traitClosedPullback Λ B)) 1)
    (shiftedActionMaps Λ (chartNearbyCycles Λ ι₀ f₀ (traitClosedPullback Λ B))
      (nearbyCyclesAction Λ f₀ (traitClosedPullback Λ B)) 1)
    ((nearbySpecialization Λ (ι := ι₀) f₀ (traitClosedPullback Λ B)) ⟦(1 : ℤ)⟧')
    (endClosedPoint k) (Category.comp_id _)
    (isIso_map_shift_map _ _ (isIso_nearbySpecialization_traitClosedPullback ℓ B hB) 1)
    (fun σ hσ => shiftedActionMaps_comp_shift_map Λ f₀ _ _ _ 1 σ hσ
      (specialTriangleAction_comp_nearbySpecialization Λ f₀ (traitClosedPullback Λ B) σ hσ))
    (-1)).trans
  ((rationalStalk_isEquivariantlyIsomorphic_of_isIso Λ
    (chartNearbyCycles Λ ι₀ f₀ ((traitClosedPullback Λ B) ⟦(1 : ℤ)⟧))
    ((chartNearbyCycles Λ ι₀ f₀ (traitClosedPullback Λ B)) ⟦(1 : ℤ)⟧)
    (nearbyCyclesAction Λ f₀ ((traitClosedPullback Λ B) ⟦(1 : ℤ)⟧))
    (shiftedActionMaps Λ (chartNearbyCycles Λ ι₀ f₀ (traitClosedPullback Λ B))
      (nearbyCyclesAction Λ f₀ (traitClosedPullback Λ B)) 1)
    (chartNearbyCyclesShiftIso Λ f₀ (traitClosedPullback Λ B) 1).hom
    (endClosedPoint k) (Category.comp_id _) inferInstance
    (fun σ hσ => nearbyCyclesAction_shift Λ f₀ (traitClosedPullback Λ B) 1 σ hσ) (-1)).symm.trans
  (nearbyStalk_isEquivariantlyIsomorphic_endGenericStalkAction k ℓ e
    ((traitClosedPullback Λ B) ⟦(1 : ℤ)⟧) C
    ((L((puncturedEndToTrait k e)^*⟦Λ⟧).commShiftIso (1 : ℤ)).app (traitClosedPullback Λ B) ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso c)))

/-- **Vanishing stalk of a complex supported at the closed point.** On the identity chart of the
end trait, let `T` be an equivariant system of vanishing-cycles maps and `B` a bounded
constructible complex with zero generic restriction and zero nearby cycles. If the generic
restriction of `Lb^* Li^* B` is `C`, then the degree `-1` stalk at the closed point of the
vanishing cycles of `B`, with the action of `T`, is equivariantly isomorphic to the generic stalk
of `C`. -/
theorem vanishingStalk_isEquivariantlyIsomorphic_endGenericStalkAction_of_closedSupport
    (e : FourierEnd) (T : VanishingCyclesMaps ι₀ f₀) (hT : T.IsEquivariant)
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing k)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing k))))))
    (hB : boundedConstructible (condensedRingObj Λ (Spec (.of (endRing k)))) B)
    (hj : IsZero (L((puncturedEndToTrait k e)^*⟦Λ⟧).obj B))
    (hΨ : IsZero (chartNearbyCycles Λ ι₀ f₀ B))
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (puncturedEnd k e)) Ab.{u + 1})
      (condensedRingObj Λ (puncturedEnd k e))))
    (c : L((puncturedEndToTrait k e)^*⟦Λ⟧).obj (traitClosedPullback Λ B) ≅ C) :
    IsEquivariantlyIsomorphic
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
          (rationalPointStalkAction Λ (vanishingCycles Λ (ι := ι₀) f₀ B)
            (T.act Λ B) (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ))
      (endGenericStalkAction k ℓ e C) :=
  have hj₀ : IsZero (L((puncturedEndToTrait k FourierEnd.zero)^*⟦Λ⟧).obj B) := hj
  have h : IsIso (traitSectionsRestriction Λ B) :=
    isIso_traitSectionsRestriction_of_isZero Λ B
      (Functor.map_isZero _ (Functor.map_isZero _ hj₀))
  (vanishingStalk_isEquivariantlyIsomorphic_shiftedSpecialStalk k ℓ T hT B hΨ (-1)).trans
    ((shiftedSpecialStalk_traitClosedPullback_isEquivariantlyIsomorphic k ℓ B h (-1)).symm.trans
      (shiftedSpecialStalk_traitClosedPullback_isEquivariantlyIsomorphic_endGenericStalkAction
        k ℓ e B hB C c))

end IdentityChart

section Trivial

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "jA" => fourierPuncturedInclusion k
/-- The shifted constant line `𝟙[1]` on the affine line, as a bounded constructible complex. Its
restriction to the punctured trait at `∞` is the trivial line shifted by one, so it is the global
input computing `F^(∞,0')(𝟙)`. -/
abbrev constantLineShift : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  (shiftFunctor (Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (1 : ℤ)).obj
    (𝟙_ (Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧))

set_option quotPrecheck false in
local notation "K₁" => constantLineShift k ℓ

/-- The pullback to the punctured trait at `0'` of the transform of `𝟙[1]` vanishes, for
`ψ ≠ 1`. -/
theorem isZero_trivialFourierTarget_punctured (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    IsZero (L((puncturedEndToTrait k .dualZero)^*⟦Λ⟧).obj
      (finiteFourierTargetComplex ℓ ψ (0 : k) K₁)) := by
  let F := boundedConstructibleArithmeticFourier k ℓ ψ
  let U := boundedConstructibleUpperStar Λ ℓ jA
  let b := finiteFourierTargetTrait k k 0
  let g := puncturedEndToGm k .dualZero
  let M := F.obj K₁
  have h : IsZero (U.obj M) :=
    ((shiftFunctor _ (1 : ℤ)).map_isZero
      (isZero_arithmeticFourier_constant_punctured k ℓ ψ hψ)).of_iso
      (U.mapIso (arithmeticFourierShiftOneIso k ℓ ψ (𝟙_ _)) ≪≫
        (U.commShiftIso (1 : ℤ)).app (F.obj (𝟙_ _)))
  have hM : IsZero (L(((jA).left)^*⟦Λ⟧).obj M.obj) :=
    ((boundedConstructible _).ι.map_isZero h).of_iso
      ((boundedConstructibleUpperStarCompatibility Λ ℓ jA).app M).symm
  have hg₁ : g ≫ (jA).left = puncturedEndToLine k .dualZero :=
    IsOpenImmersion.lift_fac (jA).left (puncturedEndToLine k .dualZero)
      (range_puncturedEndToLine_subset k .dualZero)
  have hg : g ≫ (jA).left = puncturedEndToTrait k .dualZero ≫ b :=
    hg₁.trans (puncturedEndToTrait_dualZero_comp_finiteFourierTargetTrait k).symm
  exact (L((g)^*⟦Λ⟧).map_isZero hM).of_iso
    (((leftDerivedUpperStarComp Λ (puncturedEndToTrait k .dualZero) b).app M.obj).symm ≪≫
      (leftDerivedUpperStarCompOfEq Λ hg).app M.obj)

/-- The pullback to the trait at `0'` of the transform of `𝟙[1]` is bounded constructible. -/
theorem boundedConstructible_trivialFourierTarget (ψ : AddChar k (PadicAlgCl ℓ)) :
    boundedConstructible (condensedRingObj Λ (Spec (.of (endRing k))))
      (finiteFourierTargetComplex ℓ ψ (0 : k) K₁) :=
  boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λ (finiteFourierTargetTrait k k 0)
    _ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K₁).property

/-- The generic restriction at `0'` of the pullback from the closed point of the transform of
`𝟙[1]` is the Tate twist `E(-1)`: the fibre at the origin of the transform of `𝟙[1]` is `E(-1)`,
and Tate twists are compatible with pullback. -/
theorem nonempty_trivialFourierTargetClosedPullbackIso (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty (L((puncturedEndToTrait k .dualZero)^*⟦Λ⟧).obj
        (traitClosedPullback Λ (finiteFourierTargetComplex ℓ ψ (0 : k) K₁)) ≅
      tateTwistDerived (puncturedEnd k .dualZero) ℓ (-1)) := by
  have : NeZero (ℓ : k) := neZero_natCast_of_ringChar_ne ℓ
  obtain ⟨e₀⟩ := arithmeticFourier_constant_originFibre k ℓ ψ
  let F := boundedConstructibleArithmeticFourier k ℓ ψ
  let U := boundedConstructibleUpperStar Λ ℓ (fourierOrigin k)
  let M := F.obj K₁
  let T₀ := boundedConstructibleTateTwist ℓ (fourierBase k) (-1) 0
  let e₁ : U.obj M ≅ T₀ :=
    U.mapIso (arithmeticFourierShiftOneIso k ℓ ψ (𝟙_ _)) ≪≫ (U.commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso
        (e₀ ≪≫ boundedConstructibleTateTwistShiftIso ℓ (fourierBase k) (-1) (-1)) ≪≫
      (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by decide)).app T₀
  let e₂ : L((endClosedPoint k)^*⟦Λ⟧).obj (finiteFourierTargetComplex ℓ ψ (0 : k) K₁) ≅
      tateTwistDerived (Spec (.of k)) ℓ (-1) :=
    ((leftDerivedUpperStarCompOfEq Λ (endClosedPoint_comp_finiteFourierTargetTrait_zero k)).app
        M.obj).symm ≪≫
      ((boundedConstructibleUpperStarCompatibility Λ ℓ (fourierOrigin k)).app M).symm ≪≫
      (boundedConstructible _).ι.mapIso e₁ ≪≫
      (shiftFunctorZero _ ℤ).app (tateTwistDerived (Spec (.of k)) ℓ (-1))
  exact ⟨L((puncturedEndToTrait k .dualZero)^*⟦Λ⟧).mapIso (L((endTraitBase k)^*⟦Λ⟧).mapIso e₂) ≪≫
    ((leftDerivedUpperStarCompOfEq Λ (puncturedEndToTrait_comp_endTraitBase k .dualZero)).app
      _).symm ≪≫
    upperStarTateTwistDerivedIso ℓ (puncturedEndToBase k .dualZero) (𝟙 (Spec (.of k))) (-1)⟩

/-- **Laumon (2.5.3.1)(i) at `(∞,0')`, from the chart comparison and the finite cycles.** For
`ψ ≠ 1`, the degree-one nearby stalk defining `F^(∞,0')(𝟙)`, with its arithmetic action, is
equivariantly isomorphic to the generic stalk of the Tate twist `E(-1)` on the punctured trait at
`0'`, assuming Laumon's Lemme (2.4.2.1) and Proposition (2.3.2.1). -/
theorem localFourierTrivialInfinityZero_isEquivariantlyIsomorphic
    (hChart : LocalFourierChartComparisonStatement.{u})
    (hFin : FourierFiniteVanishingCyclesStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    IsEquivariantlyIsomorphic
      (localFourierNearbyStalkAction ℓ ψ .infinityZero
        (localFourierInput (k := k) ℓ (ProEtale.LisseSheaf.unit ℓ)))
      (endGenericStalkAction k ℓ .dualZero
        (ProEtale.tateTwistDerived (puncturedEnd k .dualZero) ℓ (-1))) := by
  obtain ⟨T, hT, h⟩ := localFourierInfinityZeroNearby_isEquivariantlyIsomorphic_of_representative
    ℓ ψ hChart hFin K₁ (ProEtale.LisseSheaf.unit ℓ) (constantShiftInfinityRepresentative ℓ)
  obtain ⟨c⟩ := nonempty_trivialFourierTargetClosedPullbackIso k ℓ ψ
  exact h.trans ((rationalStalk_isEquivariantlyIsomorphic_congr Λ
    (C := finiteFourierTargetVanishingCycles ℓ ψ (0 : k) K₁)
    (C' := vanishingCycles Λ (ι := endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
      (finiteFourierTargetComplex ℓ ψ (0 : k) K₁)) rfl
    (T.act Λ (finiteFourierTargetComplex ℓ ψ (0 : k) K₁))
    (T.act Λ (finiteFourierTargetComplex ℓ ψ (0 : k) K₁))
    (fun _ _ => HEq.rfl) (x₀ := Spec.map (CommRingCat.ofHom (endResidue k)))
    (x₀' := Spec.map (CommRingCat.ofHom (endResidue k))) rfl
    (Category.comp_id _) (Category.comp_id _) (-1)).trans
    (vanishingStalk_isEquivariantlyIsomorphic_endGenericStalkAction_of_closedSupport k ℓ .dualZero
      T hT.2.1 _ (boundedConstructible_trivialFourierTarget k ℓ ψ)
      (isZero_trivialFourierTarget_punctured k ℓ ψ hψ)
      (isZero_finiteFourierTargetNearby_constantShift k ℓ ψ hψ) _ c))

end Trivial

end Langlands.Henniart.Laumon
