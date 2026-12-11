import Langlands.Geometry.LambdaAdicWeilSheafStalkOperator
import Langlands.Geometry.LambdaAdicWeilSheafStalkGalois
import Langlands.Geometry.LambdaAdicWeilSheafStalkModels

/-!
# The stalk Frobenius compatibility (S′) of Weil sheaf data

This module proves `StalkFrobeniusStatement` (`stalkFrobenius`): for Weil sheaf data `W` of a
lisse reduction system, at a geometric point `y` of `X̄` fixed by a lift `Fj` of the `j`-th
Frobenius power (`j > 0`), the stalk operator `W.stalkOperator j Fj hFj y` is conjugate to the
Frobenius of the package's stalk `W.weilSheaf.stalkAt y j hy`.

## Proof

Write `F` for the Weil sheaf, `M` for its module object over `ℚ̲̄_ℓ` (`condensedCarrier F`) and
`σ` for the geometric Frobenius of `k̄`. The conjugating isomorphism is the inverse of
`stalkGradedEquiv`: a global section of `y^* F` is a morphism `v : ℚ̄_ℓ ⟶ y^* F` (`stalkElement`),
its condensed section is a global section of `y^* M` (`condensedSectionOfAdicSection`), and the
global sections of `y^* M` are the degree zero graded piece of `Ly^*(M[0]) ≅ (y^* M)[0]`
(`gradedSingleHom`, `leftDerivedUpperStarSingleIso`), the derived stalk of the derived carrier.

1. The stalk operator is the graded piece of the endomorphism `Ψ` of `y^* M` in degree zero
   (`WeilSheafData.stalkOperator_eq_gradedHom_map`), and such a graded piece sends
   `stalkGradedHom v` to `stalkGradedHom v'` whenever the condensed section of `v` followed by
   `Ψ` is the condensed section of `v'` (`gradedHom_map_conj_stalkGradedHom`).
2. `condensedSectionOfAdicSection_comp_frobenius`: this holds for `v'` the pullback of `v` along
   `σʲ` followed by `y^*` of `(Frʲ)^* F ≅ (Fr⁻ʲ)_* F ≅ F`. By `fixedPoint_frobeniusPullback`,
   `Ψ` is `τ⁻¹`, `σ^* y^* ≅ (σ ≫ y)^* = (y ≫ Frʲ)^* ≅ Frʲ^* ⋙ y^*` and `y^*` of
   `condensedFrobeniusPowIso`. The trivialization `τ` of `σ^*` is the inverse of the unit
   comparison at the unit (the package's `upperStarIsoIdOfIsSepClosed_inv_app_tensorUnit`), so
   the first part sends a section to its pullback along `σ` (`upperStarSectionMap`,
   `condensedSectionOfAdicSection_comp_galois`). The transfer lemma
   `condensedSectionOfAdicSection_frobenius` identifies the result with the condensed section of
   `v'`.
3. The Frobenius of `F.stalkAt y j` sends the section of `v` to the section of `v'`
   (`stalkAt_frobenius_stalkSection`).

## Implementation notes

The unit of module objects is not written in this module: the sections are those of
`condensedSectionOfAdicSection`, whose type has the unit in the form of the package's statement
of `τ` at the unit. A unit elaborated here differs from it in the proofs of instance arguments
(the coequalizers of sheaves), and the kernel then unfolds `upperStarIsoIdOfIsSepClosed` to
compare components of `τ`. For the same reason, lemmas about the module object of an `ℓ`-adic
sheaf are applied to `condensedCarrier F` through versions for a module object `M` equal to it
(`condensedSectionOfAdicSection_comp_galois_of_eq`,
`condensedSectionOfAdicSection_frobenius_of_eq`).
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz LambdaAdicRealization EtaleSmoothProperPurity
open Langlands.Shimura.Coefficients Langlands.Cohomology.Weights
open scoped CategoryTheory.Obj

universe u wX wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [-instance] ModuleObjectRingedComparison.coefficientMonoid
attribute [-instance] WeilConjectures.SixFunctors.integralModel_coefficientMonObj

attribute [local instance 30000] adicStalkDerivedCategory

section Scalars

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type u} [Field Ω] [Fact (ringChar Ω ≠ ℓ)]

/-- The scalar `c` on the unit of `D(Mod_{ℚ̲̄_ℓ,s})` is the scalar `c` on the unit of
`Mod_{ℚ̲̄_ℓ,s}` placed in degree zero, conjugated by the unit comparison of the localization. -/
theorem pointScalar_eq_conj (c : PadicAlgCl ℓ) :
    haveI : IsIso (Functor.LaxMonoidal.ε (DerivedCategory.Qh (C := PointMod ℓ Ω))) :=
      inferInstanceAs (IsIso (𝟙 _))
    (pointScalar ℓ Ω c) =
      (asIso (Functor.LaxMonoidal.ε (DerivedCategory.Qh (C := PointMod ℓ Ω)))).symm.conjRingEquiv
        ((HomologicalComplex.single (PointMod ℓ Ω) (ComplexShape.up ℤ) 0 ⋙
          HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).mapEndRingHom
            (Mod.regular _) (pointUnitEndRingHom ℓ Ω c)) :=
  (RingEquiv.ofBijective ((boundedConstructible _).ι.mapEndRingHom
    (𝟙_ Dᵇc((point Ω).left)⟦Profinite.padicAlgClRingObj ℓ⟧))
      ((ObjectProperty.fullyFaithfulι _).mulEquivEnd _).bijective).apply_symm_apply _

/-- The scalar `c` on the unit of `D(Mod_{ℚ̲̄_ℓ,s})`, followed by a morphism in degree zero, is
the morphism in degree zero of the scalar `c` followed by that morphism. -/
theorem pointScalar_asHom_comp_singleFunctor_map (c : PadicAlgCl ℓ) {N : PointMod ℓ Ω}
    (w : 𝟙_ (PointMod ℓ Ω) ⟶ N) :
    (pointScalar ℓ Ω c).asHom ≫ (DerivedCategory.singleFunctor _ 0).map w =
      (DerivedCategory.singleFunctor _ 0).map ((pointUnitEndRingHom ℓ Ω c).asHom ≫ w) := by
  have : IsIso (Functor.LaxMonoidal.ε (DerivedCategory.Qh (C := PointMod ℓ Ω))) :=
    inferInstanceAs (IsIso (𝟙 _))
  have hε : Functor.LaxMonoidal.ε (DerivedCategory.Qh (C := PointMod ℓ Ω)) = 𝟙 _ := rfl
  have hinv : inv (Functor.LaxMonoidal.ε (DerivedCategory.Qh (C := PointMod ℓ Ω))) = 𝟙 _ :=
    IsIso.inv_eq_of_hom_inv_id ((Category.comp_id _).trans hε)
  rw [pointScalar_eq_conj, Iso.conjRingEquiv_apply]
  dsimp only
  rw [Iso.symm_inv, Iso.symm_hom, asIso_hom, asIso_inv, hinv, Functor.mapEndRingHom_apply_asHom,
    hε]
  simp only [Category.id_comp, Category.comp_id]
  exact (Functor.map_comp _ _ _).symm

omit [Fact (ringChar Ω ≠ ℓ)] in
/-- The two descriptions of the scalars on the unit of `Mod_{ℚ̲̄_ℓ,Spec Ω}` agree. -/
theorem scalarEndRingHom_eq_pointUnitEndRingHom (c : PadicAlgCl ℓ) :
    scalarEndRingHom ℓ (Spec (.of Ω)) c = pointUnitEndRingHom ℓ Ω c := by
  rw [scalarEndRingHom_eq_map]
  exact End.ext (Functor.mapMod_map_regularEndRingHom _ _ _)

end Scalars

section Graded

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type u} [Field Ω] [Fact (ringChar Ω ≠ ℓ)]

/-- A global section `w : 𝟙 ⟶ N` of a module object over the point, as an element of the degree
zero graded piece of `N` placed in degree zero: `𝟙⟦-0⟧ ≅ 𝟙 = 𝟙[0] ⟶ N[0]`. -/
def gradedSingleHom {N : PointMod ℓ Ω} (w : 𝟙_ (PointMod ℓ Ω) ⟶ N) :
    (gradedHom ℓ Ω (-0)).obj ((DerivedCategory.singleFunctor _ 0).obj N) :=
  gradedHomMk ℓ Ω (((shiftFunctorZero' (DerivedCategory (PointMod ℓ Ω)) (-0) neg_zero).app
    (𝟙_ (DerivedCategory (PointMod ℓ Ω)))).hom ≫ (DerivedCategory.singleFunctor _ 0).map w)

/-- `gradedSingleHom` is additive. -/
theorem gradedSingleHom_add {N : PointMod ℓ Ω} (w w' : 𝟙_ (PointMod ℓ Ω) ⟶ N) :
    gradedSingleHom (w + w') = gradedSingleHom w + gradedSingleHom w' := by
  change _ ≫ (DerivedCategory.singleFunctor _ 0).map (w + w') = _ ≫ _ + _ ≫ _
  rw [Functor.map_add, Preadditive.comp_add]

/-- `gradedSingleHom` sends the scalar multiple by `c` of a section to `c` times its image. -/
theorem gradedSingleHom_smul (c : PadicAlgCl ℓ) {N : PointMod ℓ Ω}
    (w : 𝟙_ (PointMod ℓ Ω) ⟶ N) :
    gradedSingleHom ((pointUnitEndRingHom ℓ Ω c).asHom ≫ w) = c • gradedSingleHom w := by
  apply (show Function.Injective (gradedHomHom ℓ Ω (n := -0)
    (Y := (DerivedCategory.singleFunctor _ 0).obj N)) from fun _ _ h ↦ h)
  rw [gradedHomHom_smul]
  change _ ≫ (DerivedCategory.singleFunctor _ 0).map _ =
    _ ≫ (((shiftFunctorZero' (DerivedCategory (PointMod ℓ Ω)) (-0) neg_zero).app _).hom ≫
      (DerivedCategory.singleFunctor _ 0).map w)
  rw [← pointScalar_asHom_comp_singleFunctor_map, ← Category.assoc, ← Category.assoc]
  congr 1
  exact ((shiftFunctorZero' (DerivedCategory (PointMod ℓ Ω)) (-0) neg_zero).hom.naturality
    (pointScalar ℓ Ω c).asHom).symm

/-- The graded piece of a morphism in degree zero on `gradedSingleHom`. -/
theorem gradedHom_map_singleFunctor_map_gradedSingleHom {N N' : PointMod ℓ Ω} (g : N ⟶ N')
    (w : 𝟙_ (PointMod ℓ Ω) ⟶ N) :
    ((gradedHom ℓ Ω (-0)).map ((DerivedCategory.singleFunctor _ 0).map g)).hom
        (gradedSingleHom w) = gradedSingleHom (w ≫ g) := by
  change (_ ≫ (DerivedCategory.singleFunctor _ 0).map w) ≫
      (DerivedCategory.singleFunctor _ 0).map g = _ ≫ (DerivedCategory.singleFunctor _ 0).map _
  rw [Category.assoc, Functor.map_comp]

/-- `gradedSingleHom` is bijective. -/
theorem bijective_gradedSingleHom (N : PointMod ℓ Ω) :
    Function.Bijective (gradedSingleHom (ℓ := ℓ) (N := N)) := by
  refine ⟨fun w w' h ↦ ?_, fun x ↦ ?_⟩
  · change _ ≫ (DerivedCategory.singleFunctor _ 0).map w =
      _ ≫ (DerivedCategory.singleFunctor _ 0).map w' at h
    exact (DerivedCategory.singleFunctor _ 0).map_injective ((cancel_epi _).1 h)
  · obtain ⟨w, hw⟩ := (DerivedCategory.singleFunctor (PointMod ℓ Ω) 0).map_surjective
      (((shiftFunctorZero' (DerivedCategory (PointMod ℓ Ω)) (-0) neg_zero).app
        (𝟙_ (DerivedCategory (PointMod ℓ Ω)))).inv ≫ gradedHomHom ℓ Ω x)
    refine ⟨w, ?_⟩
    change _ ≫ (DerivedCategory.singleFunctor _ 0).map w = x
    rw [hw, Iso.hom_inv_id_assoc]
    rfl

end Graded

section Sections

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- `condensedSectionOfAdicSection` is additive. -/
theorem condensedSectionOfAdicSection_add {S T : Scheme.{u}} (x : S ⟶ T) (H : AdicSheaf ℓ T)
    (v v' : AdicSheaf.unit ℓ S ⟶ (x)^*ᵃ[ℓ].obj H) :
    condensedSectionOfAdicSection x H (v + v') =
      condensedSectionOfAdicSection x H v + condensedSectionOfAdicSection x H v' := by
  rw [condensedSectionOfAdicSection, condensedSectionOfAdicSection,
    condensedSectionOfAdicSection, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- `condensedSectionOfAdicSection` is bijective. -/
theorem bijective_condensedSectionOfAdicSection {S T : Scheme.{u}} (x : S ⟶ T)
    (H : AdicSheaf ℓ T) : Function.Bijective (condensedSectionOfAdicSection x H) := by
  have h : condensedSectionOfAdicSection x H =
      ((adicSheafEquivCondensedModTensorUnitIso ℓ S).homCongr
        ((adicUpperStarCompCondensedModIso ℓ x).app H)) ∘
        (adicSheafEquivCondensedMod ℓ S).functor.map := by
    funext v
    rfl
  rw [h]
  exact (Iso.homCongr _ _).bijective.comp
    ((adicSheafEquivCondensedMod ℓ S).fullyFaithfulFunctor.map_bijective _ _)

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Fact (ringChar Ω ≠ ℓ)] {X : Scheme.{u}}

/-- The global section of `v : ℚ̄_ℓ ⟶ y^* F` as an element of the degree zero graded piece of the
derived pullback along `y` of the module object of `F` placed in degree zero:
`Ly^*(F[0]) ≅ (y^* F)[0]` (`leftDerivedUpperStarSingleIso`) and `gradedSingleHom` of the
condensed section of `v`. -/
def stalkGradedHom (y : Spec (.of Ω) ⟶ X) (F : AdicSheaf ℓ X)
    (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (y)^*ᵃ[ℓ].obj F) :
    (gradedHom ℓ Ω (-0)).obj ((upperStar (Profinite.padicAlgClRingObj ℓ) y).leftDerivedFunctor.obj
      ((DerivedCategory.singleFunctor _ 0).obj ((adicSheafEquivCondensedMod ℓ X).functor.obj F))) :=
  ((gradedHom ℓ Ω (-0)).map (leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) y
    ((adicSheafEquivCondensedMod ℓ X).functor.obj F)).inv).hom
      (gradedSingleHom (condensedSectionOfAdicSection y F v))

omit [IsSepClosed Ω] in
/-- `stalkGradedHom` is additive. -/
theorem stalkGradedHom_add (y : Spec (.of Ω) ⟶ X) (F : AdicSheaf ℓ X)
    (v v' : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (y)^*ᵃ[ℓ].obj F) :
    stalkGradedHom y F (v + v') = stalkGradedHom y F v + stalkGradedHom y F v' := by
  rw [stalkGradedHom, stalkGradedHom, stalkGradedHom, condensedSectionOfAdicSection_add,
    gradedSingleHom_add, map_add]

/-- `stalkGradedHom` sends a section followed by the multiplication by `c` to `c` times its
image. -/
theorem stalkGradedHom_comp_smul (y : Spec (.of Ω) ⟶ X) (F : AdicSheaf ℓ X)
    (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (y)^*ᵃ[ℓ].obj F) (c : PadicAlgCl ℓ) :
    stalkGradedHom y F (v ≫ AdicSheaf.smul (ULift.up c) _) = c • stalkGradedHom y F v := by
  rw [stalkGradedHom, stalkGradedHom, ← AdicSheaf.smul_comp,
    condensedSectionOfAdicSection_smul_comp Ω y F c v, scalarEndRingHom_eq_pointUnitEndRingHom,
    gradedSingleHom_smul, map_smul]

omit [IsSepClosed Ω] in
/-- `stalkGradedHom` is bijective. -/
theorem bijective_stalkGradedHom (y : Spec (.of Ω) ⟶ X) (F : AdicSheaf ℓ X) :
    Function.Bijective (stalkGradedHom y F) := by
  have h : stalkGradedHom y F = ((gradedHom ℓ Ω (-0)).mapIso
      (leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) y
        ((adicSheafEquivCondensedMod ℓ X).functor.obj F)).symm).toLinearEquiv ∘
      gradedSingleHom ∘ condensedSectionOfAdicSection y F := by
    funext v
    rfl
  rw [h]
  exact (LinearEquiv.bijective _).comp
    ((bijective_gradedSingleHom _).comp (bijective_condensedSectionOfAdicSection y F))

/-- **The stalk as a derived stalk.** The global sections of `y^* F`, for an `ℓ`-adic sheaf `F` and
a geometric point `y`, are linearly isomorphic to the degree zero graded piece of the derived
pullback along `y` of the module object of `F` placed in degree zero, the global section of
`v : ℚ̄_ℓ ⟶ y^* F` corresponding to `stalkGradedHom y F v`. -/
def stalkGradedEquiv (y : Spec (.of Ω) ⟶ X) (F : AdicSheaf ℓ X) :
    (WeilCoefficients.toModuleCat ℓ).obj ((Sheaf.Γ (Scheme.ProEt.topology (Spec (.of Ω)))
        (WeilCoefficients.{u} ℓ)).obj ((y)^*[WeilCoefficients.{u} ℓ].obj F.X)) ≃ₗ[PadicAlgCl ℓ]
      (gradedHom ℓ Ω (-0)).obj ((upperStar (Profinite.padicAlgClRingObj ℓ) y).leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj ((adicSheafEquivCondensedMod ℓ X).functor.obj F)))
            :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ stalkGradedHom y F ((Equiv.ofBijective _ (bijective_stalkElement F y)).symm
        x)
      map_add' := fun x x' ↦ by
        obtain ⟨v, rfl⟩ := (bijective_stalkElement F y).2 x
        obtain ⟨v', rfl⟩ := (bijective_stalkElement F y).2 x'
        rw [← stalkElement_add, Equiv.ofBijective_symm_apply_apply,
          Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_symm_apply_apply,
          stalkGradedHom_add]
      map_smul' := fun c x ↦ by
        obtain ⟨v, rfl⟩ := (bijective_stalkElement F y).2 x
        rw [RingHom.id_apply, ← stalkElement_comp_smul, Equiv.ofBijective_symm_apply_apply,
          Equiv.ofBijective_symm_apply_apply, stalkGradedHom_comp_smul] }
    ((bijective_stalkGradedHom y F).comp (Equiv.ofBijective _ (bijective_stalkElement F
        y)).symm.bijective)

/-- `stalkGradedEquiv` on the global section of a section. -/
theorem stalkGradedEquiv_stalkElement (y : Spec (.of Ω) ⟶ X) (F : AdicSheaf ℓ X)
    (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (y)^*ᵃ[ℓ].obj F) :
    stalkGradedEquiv y F (stalkElement v) = stalkGradedHom y F v :=
  congrArg (stalkGradedHom y F) (Equiv.ofBijective_symm_apply_apply _ (bijective_stalkElement F y)
      v)

omit [IsSepClosed Ω] in
/-- The graded piece in degree zero of the derived pullback of `F[0]` along `y`, of an
endomorphism `g` of `y^* F` placed in degree zero (conjugated by `Ly^*(F[0]) ≅ (y^* F)[0]`), sends
`stalkGradedHom v` to `stalkGradedHom v'` when the condensed section of `v` followed by `g` is the
condensed section of `v'`. -/
theorem gradedHom_map_conj_stalkGradedHom (y : Spec (.of Ω) ⟶ X) (F : AdicSheaf ℓ X)
    (g : (upperStar (Profinite.padicAlgClRingObj ℓ) y).obj
        ((adicSheafEquivCondensedMod ℓ X).functor.obj F) ⟶
      (upperStar (Profinite.padicAlgClRingObj ℓ) y).obj
        ((adicSheafEquivCondensedMod ℓ X).functor.obj F))
    (v v' : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (y)^*ᵃ[ℓ].obj F)
    (hv : condensedSectionOfAdicSection y F v ≫ g = condensedSectionOfAdicSection y F v') :
    ((gradedHom ℓ Ω (-0)).map
        ((leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) y
            ((adicSheafEquivCondensedMod ℓ X).functor.obj F)).hom ≫
          (DerivedCategory.singleFunctor _ 0).map g ≫
          (leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) y
            ((adicSheafEquivCondensedMod ℓ X).functor.obj F)).inv)).hom
        (stalkGradedHom y F v) =
      stalkGradedHom y F v' := by
  have h := gradedHom_map_singleFunctor_map_gradedSingleHom (ℓ := ℓ) (Ω := Ω) g
    (condensedSectionOfAdicSection y F v)
  rw [hv] at h
  rw [stalkGradedHom, stalkGradedHom, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← Functor.map_comp, Iso.inv_hom_id_assoc, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  exact congrArg (fun z ↦ ((gradedHom ℓ Ω (-0)).map
    (leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) y
      ((adicSheafEquivCondensedMod ℓ X).functor.obj F)).inv).hom z) h

end Sections

section Frobenius

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The Galois action `x^* M ⟶ σ^* x^* M ≅ (σ ≫ x)^* M = t^* M` at a separably closed point,
through the trivialization `upperStarIsoIdOfIsSepClosed` of `σ^*`, sends the condensed section of
an `ℓ`-adic section to its pullback along `σ` (`upperStarSectionMap`), for `σ ≫ x = t`. -/
@[reassoc]
theorem condensedSectionOfAdicSection_comp_galois {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {T : Scheme.{u}} (σ : Spec (.of Ω) ⟶ Spec (.of Ω)) (x : Spec (.of Ω) ⟶ T) {t : Spec (.of Ω) ⟶ T}
    (h : σ ≫ x = t) (H : AdicSheaf ℓ T) (w : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (x)^*ᵃ[ℓ].obj H) :
    condensedSectionOfAdicSection x H w ≫
        (upperStarIsoIdOfIsSepClosed (Ω := Ω) (Profinite.padicAlgClRingObj ℓ) σ).inv.app
          ((x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj ((adicSheafEquivCondensedMod ℓ T).functor.obj
              H)) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) σ x).inv.app
          ((adicSheafEquivCondensedMod ℓ T).functor.obj H) ≫
        eqToHom (congrArg (fun s ↦ (s)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
          ((adicSheafEquivCondensedMod ℓ T).functor.obj H)) h) =
      upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) σ h
        ((adicSheafEquivCondensedMod ℓ T).functor.obj H) (condensedSectionOfAdicSection x H w) := by
  have hn := (upperStarIsoIdOfIsSepClosed (Ω := Ω) (Profinite.padicAlgClRingObj ℓ) σ).inv.naturality
    (condensedSectionOfAdicSection x H w)
  rw [Functor.id_map] at hn
  rw [reassoc_of% hn, upperStarIsoIdOfIsSepClosed_inv_app_tensorUnit, upperStarSectionMap]

/-- `condensedSectionOfAdicSection_comp_galois` for a module object `M` equal to the module object
of `H`. -/
@[reassoc]
theorem condensedSectionOfAdicSection_comp_galois_of_eq {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {T : Scheme.{u}} (σ : Spec (.of Ω) ⟶ Spec (.of Ω)) (x : Spec (.of Ω) ⟶ T) {t : Spec (.of Ω) ⟶ T}
    (h : σ ≫ x = t) (H : AdicSheaf ℓ T) (w : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (x)^*ᵃ[ℓ].obj H)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) T))
    (hM : (adicSheafEquivCondensedMod ℓ T).functor.obj H = M) :
    (condensedSectionOfAdicSection x H w ≫
        eqToHom (congrArg (fun N ↦ (x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj N) hM)) ≫
        (upperStarIsoIdOfIsSepClosed (Ω := Ω) (Profinite.padicAlgClRingObj ℓ) σ).inv.app
          ((x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) σ x).inv.app M ≫
        eqToHom (congrArg (fun s ↦ (s)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M) h) =
      upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) σ h M
        (condensedSectionOfAdicSection x H w ≫
          eqToHom (congrArg (fun N ↦ (x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj N) hM)) := by
  subst hM
  simp only [eqToHom_refl, Category.comp_id]
  exact condensedSectionOfAdicSection_comp_galois σ x h H w


variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))] [Fact (ringChar k ≠ ℓ)]

/-- `condensedFrobeniusPowIso`, unfolded. -/
theorem condensedFrobeniusPowIso_eq (F : WeilSheaf k ℓ X₀) (j : ℕ) :
    condensedFrobeniusPowIso F j =
      (upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ j)).app
          (condensedCarrier F) ≪≫
        (adicLowerStarCompCondensedModIso ℓ (fibreGaloisFrobenius k X₀ j).inv).symm.app
          F.obj.carrier ≪≫
        (adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.mapIso
          (F.frobeniusPowIso j) :=
  rfl

omit [Fact (ringChar k ≠ ℓ)] in
/-- `fibreFrobeniusPullbackIso`, unfolded, with the absolute Frobenius written as the absolute
Frobenius of `(geometricFibre k X₀).base.left`. -/
theorem fibreFrobeniusPullbackIso_eq_iterateFrobenius (j : ℕ)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    fibreFrobeniusPullbackIso (ℓ := ℓ) j Fj hFr =
      CondensedRing.upperStarCongr (Profinite.padicAlgClRingObj ℓ)
          (show Fj.left = ((geometricFibre k X₀).base.left).iterateFrobenius
            (FiniteField.ringChar_prime k) (X₀ ↘ Spec (.of k)).isOfCharacteristic_geometricFiber
            (FiniteField.frobeniusExponent k * j) ≫ (fibreGaloisFrobenius k X₀ j).hom from hFr) ≪≫
        upperStarComp (Profinite.padicAlgClRingObj ℓ)
          (((geometricFibre k X₀).base.left).iterateFrobenius (FiniteField.ringChar_prime k)
            (X₀ ↘ Spec (.of k)).isOfCharacteristic_geometricFiber
            (FiniteField.frobeniusExponent k * j))
          (fibreGaloisFrobenius k X₀ j).hom ≪≫
        Functor.isoWhiskerLeft _ (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ)
          (X := (geometricFibre k X₀).base.left)
          (FiniteField.ringChar_prime k) (X₀ ↘ Spec (.of k)).isOfCharacteristic_geometricFiber
          (FiniteField.frobeniusExponent k * j)) ≪≫
        Functor.rightUnitor _ :=
  rfl

/-- **The Weil structure at a fixed point, on the condensed carrier.** For `y = y ≫ Fj`,
`y ≫ Frʲ = σ ≫ y` and `F_Ω ≫ σ = 𝟙`, `F_Ω` the absolute `|k|ʲ`-power Frobenius of `Spec Ω`:
`y^* = (y ≫ Fj)^* ≅ Fj^* ⋙ y^*` followed by `y^*` of `fibreFrobeniusPullbackIso` is the
trivialization of `σ^*` (inverted), `σ^* y^* ≅ (σ ≫ y)^* = (y ≫ Frʲ)^* ≅ Frʲ^* ⋙ y^*`; here both
sides are followed by `y^*` of `condensedFrobeniusPowIso`. -/
theorem fixedPoint_frobeniusPullback_condensedCarrier (F : WeilSheaf k ℓ X₀) (j : ℕ)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (hΩ : (ringChar k : Γ(Spec (.of Ω), ⊤)) = 0)
    (σ : Spec (.of Ω) ⟶ Spec (.of Ω))
    (hσ : (Spec (.of Ω)).iterateFrobenius (FiniteField.ringChar_prime k) hΩ
      (FiniteField.frobeniusExponent k * j) ≫ σ = 𝟙 _)
    (y : Spec (.of Ω) ⟶ (geometricFibre k X₀).base.left) (hfix : y = y ≫ Fj.left)
    (hy : y ≫ (fibreGaloisFrobenius k X₀ j).hom = σ ≫ y) :
    eqToHom (congrArg (fun z ↦ (upperStar (Profinite.padicAlgClRingObj ℓ) z).obj (condensedCarrier
        F)) hfix) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) y Fj.left).hom.app (condensedCarrier F) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) y).map ((fibreFrobeniusPullbackIso j Fj
            hFr).hom.app (condensedCarrier F)) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) y).map (condensedFrobeniusPowIso F j).hom =
      (upperStarIsoIdOfIsSepClosed (Ω := Ω) (Profinite.padicAlgClRingObj ℓ) σ).inv.app
          ((upperStar (Profinite.padicAlgClRingObj ℓ) y).obj (condensedCarrier F)) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) σ y).inv.app (condensedCarrier F) ≫
        eqToHom (congrArg (fun z ↦ (upperStar (Profinite.padicAlgClRingObj ℓ) z).obj
            (condensedCarrier F)) hy.symm) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) y (fibreGaloisFrobenius k X₀ j).hom).hom.app
            (condensedCarrier F) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) y).map (condensedFrobeniusPowIso F j).hom :=
  @fixedPoint_frobeniusPullback_of_eq_assoc _ _ _ _ _ (FiniteField.ringChar_prime k) _ _ _ _ hFr
    _ _ _ hΩ σ hσ y hfix hy _ (fibreFrobeniusPullbackIso_eq_iterateFrobenius j Fj hFr) _ _ _

/-- `condensedSectionOfAdicSection_comp_galois` on the condensed carrier of a Weil sheaf, followed
by `(y ≫ Frʲ)^* ≅ Frʲ^* ⋙ y^*` and `y^*` of `condensedFrobeniusPowIso`. -/
theorem condensedSectionOfAdicSection_comp_galois_condensedCarrier (F : WeilSheaf k ℓ X₀)
    (j : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (σ : Spec (.of Ω) ⟶ Spec (.of Ω))
    (y : Spec (.of Ω) ⟶ (geometricFibre k X₀).base.left)
    (hy : y ≫ (fibreGaloisFrobenius k X₀ j).hom = σ ≫ y)
    (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (y)^*ᵃ[ℓ].obj F.obj.carrier) :
    condensedSectionOfAdicSection y F.obj.carrier v ≫
        (upperStarIsoIdOfIsSepClosed (Ω := Ω) (Profinite.padicAlgClRingObj ℓ) σ).inv.app
          ((upperStar (Profinite.padicAlgClRingObj ℓ) y).obj (condensedCarrier F)) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) σ y).inv.app (condensedCarrier F) ≫
        eqToHom (congrArg (fun z ↦ (upperStar (Profinite.padicAlgClRingObj ℓ) z).obj
            (condensedCarrier F)) hy.symm) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) y (fibreGaloisFrobenius k X₀ j).hom).hom.app
            (condensedCarrier F) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) y).map (condensedFrobeniusPowIso F j).hom =
      upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) σ hy.symm (condensedCarrier F)
          (condensedSectionOfAdicSection y F.obj.carrier v) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) y (fibreGaloisFrobenius k X₀ j).hom).hom.app
            (condensedCarrier F) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) y).map (condensedFrobeniusPowIso F j).hom := by
  have h := condensedSectionOfAdicSection_comp_galois_of_eq_assoc σ y hy.symm F.obj.carrier v
    (condensedCarrier F) rfl
    ((upperStarComp (Profinite.padicAlgClRingObj ℓ) y (fibreGaloisFrobenius k X₀ j).hom).hom.app
        (condensedCarrier F) ≫
      (upperStar (Profinite.padicAlgClRingObj ℓ) y).map (condensedFrobeniusPowIso F j).hom)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact h

/-- **The Weil structure on condensed sections at a fixed point.** The condensed section of an
`ℓ`-adic section `v` of `y^* F`, followed by `y^* = (y ≫ Fj)^* ≅ Fj^* ⋙ y^*` and `y^*` of
`fibreFrobeniusPullbackIso` and `condensedFrobeniusPowIso`, is the pullback of the section along
`σ` (`upperStarSectionMap`) followed by `(y ≫ Frʲ)^* ≅ Frʲ^* ⋙ y^*` and `y^*` of
`condensedFrobeniusPowIso`. -/
theorem condensedSectionOfAdicSection_comp_frobeniusPullback (F : WeilSheaf k ℓ X₀) (j : ℕ)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (hΩ : (ringChar k : Γ(Spec (.of Ω), ⊤)) = 0)
    (σ : Spec (.of Ω) ⟶ Spec (.of Ω))
    (hσ : (Spec (.of Ω)).iterateFrobenius (FiniteField.ringChar_prime k) hΩ
      (FiniteField.frobeniusExponent k * j) ≫ σ = 𝟙 _)
    (y : Spec (.of Ω) ⟶ (geometricFibre k X₀).base.left) (hfix : y = y ≫ Fj.left)
    (hy : y ≫ (fibreGaloisFrobenius k X₀ j).hom = σ ≫ y)
    (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (y)^*ᵃ[ℓ].obj F.obj.carrier) :
    condensedSectionOfAdicSection y F.obj.carrier v ≫
        eqToHom (congrArg (fun z ↦ (upperStar (Profinite.padicAlgClRingObj ℓ) z).obj
            (condensedCarrier F)) hfix) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) y Fj.left).hom.app (condensedCarrier F) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) y).map ((fibreFrobeniusPullbackIso j Fj
            hFr).hom.app (condensedCarrier F) ≫
          (condensedFrobeniusPowIso F j).hom) =
      upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) σ hy.symm (condensedCarrier F)
          (condensedSectionOfAdicSection y F.obj.carrier v) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) y (fibreGaloisFrobenius k X₀ j).hom).hom.app
            (condensedCarrier F) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) y).map (condensedFrobeniusPowIso F j).hom := by
  have hB := fixedPoint_frobeniusPullback_condensedCarrier F j Fj hFr hΩ σ hσ y hfix hy
  have hG := condensedSectionOfAdicSection_comp_galois_condensedCarrier F j σ y hy v
  have hM := (upperStar (Profinite.padicAlgClRingObj ℓ) y).map_comp
    ((fibreFrobeniusPullbackIso j Fj hFr).hom.app (condensedCarrier F))
    (condensedFrobeniusPowIso F j).hom
  exact (congrArg (fun g ↦ condensedSectionOfAdicSection y F.obj.carrier v ≫
    eqToHom (congrArg (fun z ↦ (upperStar (Profinite.padicAlgClRingObj ℓ) z).obj (condensedCarrier
        F)) hfix) ≫
      (upperStarComp (Profinite.padicAlgClRingObj ℓ) y Fj.left).hom.app (condensedCarrier F) ≫
          g) hM).trans
    ((congrArg (fun g ↦ condensedSectionOfAdicSection y F.obj.carrier v ≫ g) hB).trans hG)

/-- `condensedFrobeniusPowIso`, unfolded on morphisms. -/
theorem condensedFrobeniusPowIso_hom_eq (F : WeilSheaf k ℓ X₀) (j : ℕ) :
    (condensedFrobeniusPowIso F j).hom =
      (upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀
          j)).hom.app (condensedCarrier F) ≫
        (adicLowerStarCompCondensedModIso ℓ (fibreGaloisFrobenius k X₀ j).inv).inv.app
          F.obj.carrier ≫
        (adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.map
          (F.frobeniusPowIso j).hom :=
  congrArg Iso.hom (condensedFrobeniusPowIso_eq F j)

/-- `condensedSectionOfAdicSection_frobenius` on the condensed carrier of a Weil sheaf, with
`condensedFrobeniusPowIso` unfolded. -/
theorem condensedSectionOfAdicSection_frobeniusPow_unfold (F : WeilSheaf k ℓ X₀) (j : ℕ)
    {Ω : Type u} [Field Ω] (σ : Spec (.of Ω) ⟶ Spec (.of Ω))
    (y : Spec (.of Ω) ⟶ (geometricFibre k X₀).base.left)
    (hy : y ≫ (fibreGaloisFrobenius k X₀ j).hom = σ ≫ y)
    (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (y)^*ᵃ[ℓ].obj F.obj.carrier) :
    condensedSectionOfAdicSection y F.obj.carrier
        (adicUpperStarSectionMap σ y hy.symm F.obj.carrier v ≫
          (adicUpperStarComp ℓ y (fibreGaloisFrobenius k X₀ j).hom).hom.app F.obj.carrier ≫
          (y)^*ᵃ[ℓ].map ((adicUpperStarIsoLowerStarInv ℓ (fibreGaloisFrobenius k X₀ j)).hom.app
            F.obj.carrier ≫ (F.frobeniusPowIso j).hom)) =
      upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) σ hy.symm (condensedCarrier F)
          (condensedSectionOfAdicSection y F.obj.carrier v) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) y (fibreGaloisFrobenius k X₀ j).hom).hom.app
            (condensedCarrier F) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) y).map
          ((upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀
              j)).hom.app
              (condensedCarrier F) ≫
            (adicLowerStarCompCondensedModIso ℓ (fibreGaloisFrobenius k X₀ j).inv).inv.app
              F.obj.carrier ≫
            (adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.map
              (F.frobeniusPowIso j).hom) := by
  have h := condensedSectionOfAdicSection_frobenius_of_eq y σ (fibreGaloisFrobenius k X₀ j)
    hy.symm F.obj.carrier F.obj.carrier (F.frobeniusPowIso j).hom v (condensedCarrier F) rfl
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  exact h

/-- **The Frobenius of `ℓ`-adic sections in the condensed model.** The condensed section of the
pullback of `v` along `σ` followed by `y^*` of `(Frʲ)^* F ≅ (Fr⁻ʲ)_* F ≅ F` is the pullback along
`σ` of the condensed section of `v` (`upperStarSectionMap`) followed by
`(y ≫ Frʲ)^* ≅ Frʲ^* ⋙ y^*` and `y^*` of `condensedFrobeniusPowIso`. -/
theorem condensedSectionOfAdicSection_frobeniusPow (F : WeilSheaf k ℓ X₀) (j : ℕ)
    {Ω : Type u} [Field Ω] (σ : Spec (.of Ω) ⟶ Spec (.of Ω))
    (y : Spec (.of Ω) ⟶ (geometricFibre k X₀).base.left)
    (hy : y ≫ (fibreGaloisFrobenius k X₀ j).hom = σ ≫ y)
    (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (y)^*ᵃ[ℓ].obj F.obj.carrier) :
    condensedSectionOfAdicSection y F.obj.carrier
        (adicUpperStarSectionMap σ y hy.symm F.obj.carrier v ≫
          (adicUpperStarComp ℓ y (fibreGaloisFrobenius k X₀ j).hom).hom.app F.obj.carrier ≫
          (y)^*ᵃ[ℓ].map ((adicUpperStarIsoLowerStarInv ℓ (fibreGaloisFrobenius k X₀ j)).hom.app
            F.obj.carrier ≫ (F.frobeniusPowIso j).hom)) =
      upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) σ hy.symm (condensedCarrier F)
          (condensedSectionOfAdicSection y F.obj.carrier v) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) y (fibreGaloisFrobenius k X₀ j).hom).hom.app
            (condensedCarrier F) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) y).map (condensedFrobeniusPowIso F j).hom := by
  have h := condensedSectionOfAdicSection_frobeniusPow_unfold F j σ y hy v
  rw [← condensedFrobeniusPowIso_hom_eq F j] at h
  exact h

/-- **The Weil structure on condensed sections at a fixed point, as an `ℓ`-adic section.** For a
separably closed field `Ω`, an endomorphism `σ` of `Spec Ω` with `F_Ω ≫ σ = 𝟙` for its
absolute `|k|ʲ`-power Frobenius `F_Ω`, a lift `Fj = F ≫ Frʲ` and a point `y : Spec Ω ⟶ X̄` with
`y = y ≫ Fj` and `y ≫ Frʲ = σ ≫ y`, the condensed section of an `ℓ`-adic section `v` of `y^* F`,
followed by `y^* = (y ≫ Fj)^* ≅ Fj^* ⋙ y^*` and `y^*` of `fibreFrobeniusPullbackIso` and
`condensedFrobeniusPowIso`, is the condensed section of the pullback of `v` along `σ` followed by
`y^*` of `(Frʲ)^* F ≅ (Fr⁻ʲ)_* F ≅ F`. -/
theorem condensedSectionOfAdicSection_comp_frobenius (F : WeilSheaf k ℓ X₀) (j : ℕ)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (hΩ : (ringChar k : Γ(Spec (.of Ω), ⊤)) = 0)
    (σ : Spec (.of Ω) ⟶ Spec (.of Ω))
    (hσ : (Spec (.of Ω)).iterateFrobenius (FiniteField.ringChar_prime k) hΩ
      (FiniteField.frobeniusExponent k * j) ≫ σ = 𝟙 _)
    (y : Spec (.of Ω) ⟶ (geometricFibre k X₀).base.left) (hfix : y = y ≫ Fj.left)
    (hy : y ≫ (fibreGaloisFrobenius k X₀ j).hom = σ ≫ y)
    (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (y)^*ᵃ[ℓ].obj F.obj.carrier) :
    condensedSectionOfAdicSection y F.obj.carrier v ≫
        eqToHom (congrArg (fun z ↦ (upperStar (Profinite.padicAlgClRingObj ℓ) z).obj
            (condensedCarrier F)) hfix) ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) y Fj.left).hom.app (condensedCarrier F) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) y).map
          ((fibreFrobeniusPullbackIso j Fj hFr).hom.app (condensedCarrier F) ≫
            (condensedFrobeniusPowIso F j).hom) =
      condensedSectionOfAdicSection y F.obj.carrier
        (adicUpperStarSectionMap σ y hy.symm F.obj.carrier v ≫
          (adicUpperStarComp ℓ y (fibreGaloisFrobenius k X₀ j).hom).hom.app F.obj.carrier ≫
          (y)^*ᵃ[ℓ].map ((adicUpperStarIsoLowerStarInv ℓ (fibreGaloisFrobenius k X₀ j)).hom.app
            F.obj.carrier ≫ (F.frobeniusPowIso j).hom)) :=
  (condensedSectionOfAdicSection_comp_frobeniusPullback F j Fj hFr hΩ σ hσ y hfix hy v).trans
    (condensedSectionOfAdicSection_frobeniusPow F j σ y hy v).symm

end Frobenius

section Statement

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))]
  {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
  {P : CoefficientPresentation ℓ 𝒪 K}
  {D : ComparisonData.{u, wX, wY, wR} P (Ω := AlgebraicClosure k)} {L : LisseSystems 𝒪 X₀}

/-- **The stalk operator on sections.** At a geometric point `y` fixed by a lift `Fj` of the
`j`-th Frobenius power, with `y ≫ Frʲ = σʲ ≫ y`, the stalk operator of `W` sends the element
`stalkGradedHom v` of the derived stalk to `stalkGradedHom` of the pullback of `v` along `σʲ`
followed by `y^*` of `(Frʲ)^* F ≅ (Fr⁻ʲ)_* F ≅ F`. -/
theorem WeilSheafData.stalkOperator_stalkGradedHom (W : WeilSheafData X₀ D L) (j : ℕ)
    (hj : 0 < j) (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
    (y : fixedPoints (geometricFibre k X₀).base.hom (𝟙 _) (𝟙 _) Fj.left)
    (hy : y.1 ≫ (fibreGaloisFrobenius k X₀ j).hom = (specGeometricFrobenius k ^ j).asIso.hom ≫ y.1)
    (v : AdicSheaf.unit ℓ (Spec (@CommRingCat.of (AlgebraicClosure k) Field.toCommRing)) ⟶
      (y.1)^*ᵃ[ℓ].obj W.weilSheaf.obj.carrier) :
    (W.stalkOperator j Fj hFj y).hom
        (stalkGradedHom (Ω := AlgebraicClosure k) y.1 W.weilSheaf.obj.carrier v) =
      stalkGradedHom (Ω := AlgebraicClosure k) y.1 W.weilSheaf.obj.carrier
        (adicUpperStarSectionMap (specGeometricFrobenius k ^ j).asIso.hom y.1 hy.symm
            W.weilSheaf.obj.carrier v ≫
          (adicUpperStarComp ℓ y.1 (fibreGaloisFrobenius k X₀ j).hom).hom.app
            W.weilSheaf.obj.carrier ≫
          (y.1)^*ᵃ[ℓ].map ((adicUpperStarIsoLowerStarInv ℓ (fibreGaloisFrobenius k X₀ j)).hom.app
            W.weilSheaf.obj.carrier ≫ (W.weilSheaf.frobeniusPowIso j).hom)) := by
  have hv := condensedSectionOfAdicSection_comp_frobenius W.weilSheaf j Fj
    (fibreFrobeniusLift_left_eq X₀ j Fj hFj) (isOfCharacteristic_specAlgebraicClosure k) _
    (iterateFrobenius_comp_specGeometricFrobenius_pow k j) y.1 (fixedPoint_eq_comp y) hy v
  have h := gradedHom_map_conj_stalkGradedHom (Ω := AlgebraicClosure k) y.1
    W.weilSheaf.obj.carrier _ v _ hv
  rw [W.stalkOperator_eq_gradedHom_map j hj Fj hFj y]
  exact h

end Statement

/-- **(S′) for all Weil sheaf data.** The linear isomorphism `e` is the inverse of
`stalkGradedEquiv`, identifying the global sections of `y^* F` with the degree zero graded piece of
the derived stalk. -/
theorem stalkFrobenius : StalkFrobeniusStatement.{u, wX, wY, wR} := by
  intro k _ _ X₀ _ _ _ _ ℓ _ _ _ _ 𝒪 K _ _ _ _ P D L W j hj Fj hFj y hy
  refine ⟨(stalkGradedEquiv (Ω := AlgebraicClosure k) y.1 W.weilSheaf.obj.carrier).symm,
    LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (bijective_stalkGradedHom (Ω := AlgebraicClosure k) y.1
    W.weilSheaf.obj.carrier).2 x
  have h1 := WeilSheafData.stalkOperator_stalkGradedHom W j hj Fj hFj y hy v
  have h2 := stalkGradedEquiv_stalkElement (Ω := AlgebraicClosure k) y.1 W.weilSheaf.obj.carrier v
  have h3 := stalkGradedEquiv_stalkElement (Ω := AlgebraicClosure k) y.1 W.weilSheaf.obj.carrier
    (adicUpperStarSectionMap (specGeometricFrobenius k ^ j).asIso.hom y.1 hy.symm
        W.weilSheaf.obj.carrier v ≫
      (adicUpperStarComp ℓ y.1 (fibreGaloisFrobenius k X₀ j).hom).hom.app
        W.weilSheaf.obj.carrier ≫
      (y.1)^*ᵃ[ℓ].map ((adicUpperStarIsoLowerStarInv ℓ (fibreGaloisFrobenius k X₀ j)).hom.app
        W.weilSheaf.obj.carrier ≫ (W.weilSheaf.frobeniusPowIso j).hom))
  have h4 := stalkAt_frobenius_stalkSection W.weilSheaf y.1 j hy v
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  rw [h1, ← h2, ← h3]
  refine ((stalkGradedEquiv (Ω := AlgebraicClosure k) y.1
    W.weilSheaf.obj.carrier).symm_apply_apply _).trans (h4.symm.trans ?_)
  exact congrArg (W.weilSheaf.stalkAt y.1 j hy).frobenius ((stalkGradedEquiv
    (Ω := AlgebraicClosure k) y.1 W.weilSheaf.obj.carrier).symm_apply_apply _).symm

end Langlands.Geometry.LambdaAdicWeilSheaf
