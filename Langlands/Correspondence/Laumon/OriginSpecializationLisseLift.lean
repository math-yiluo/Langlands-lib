import Langlands.Correspondence.Laumon.CurvePerverseOriginGenericConeInputs
import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLift
import Langlands.Correspondence.Laumon.TraitLowerShriekVanishing
import Langlands.Correspondence.Laumon.TraitSpecializationFunctor
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.EssentialImage

/-! # The lisse lift of the arithmetic specialization quotient -/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

private theorem transport_distinguished_triangle {D : Type*} [Category D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (T : Triangle D) (hT : T ∈ distTriang D) {A B : D} (e₁ : A ≅ T.obj₁) (e₃ : B ≅ T.obj₃) :
    ∃ (a : A ⟶ T.obj₂) (c : B ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk a (T.mor₂ ≫ e₃.inv) c ∈ distTriang D := by
  refine ⟨e₁.hom ≫ T.mor₁, e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧', ?_⟩
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e₁ (Iso.refl _) e₃ ?_ ?_ ?_)
  · exact Category.comp_id _
  · change (T.mor₂ ≫ e₃.inv) ≫ e₃.hom = 𝟙 _ ≫ T.mor₂
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  · change (e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧') ≫ e₁.hom⟦(1 : ℤ)⟧' = e₃.hom ≫ T.mor₃
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
    rw [(shiftFunctor D (1 : ℤ)).map_id, Category.comp_id]

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ[" X "]" => DerivedCategory (Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "T₀" => endTrait k FourierEnd.zero
local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "b₀" => endTraitBase k
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero

/-- Lisse sheaves on the arithmetic generic point as complexes in degree zero. -/
abbrev originLisseInput : LocalFourierEndLisse k ℓ .zero ⥤ DΛ[η₀] :=
  lisseComplexFunctor ℓ η₀ ⋙ (boundedConstructible _).ι

/-- Restrict to the origin trait, take the generically restricted specialization cone, and
shift by `[-1]`. -/
def originShiftedGenericCone : Dᵇc((fourierLine k).left)⟦Λ⟧ ⥤ DΛ[η₀] :=
  localFourierSourceRestriction ℓ .zeroInfinity ⋙
    traitSpecializationGenericConeFunctor (k := k) Λ ⋙ shiftFunctor _ (-1 : ℤ)

private theorem isIso_originSectionsRestriction (M : DΛ[T₀]) :
    IsIso (traitSectionsRestriction Λ M) :=
  isIso_traitSectionsRestriction_of_traitLowerShriekSectionsVanishing Λ
    (traitLowerShriekSectionsVanishing (k := k) Λ) M

private def originConeExtensionIso :
    traitSpecializationGenericConeFunctor (k := k) Λ ⋙ D((j₀)_!open⟦Λ⟧) ≅
      (traitSpecializationCounitCone (k := k) Λ).functor :=
  let adj := derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j₀
  NatIso.ofComponents
    (fun M => @asIso _ _ _ _ (adj.counit.app ((traitSpecializationCounitCone (k := k) Λ).functor.obj M))
      (isIso_traitSpecializationCounitConeExtension Λ M (isIso_originSectionsRestriction k ℓ M)))
    (fun _ => adj.counit.naturality _)

variable [Fintype k] [Fact (ringChar k ≠ ℓ)]

private theorem originShiftedGenericCone_mem_essImage
    (hdeg : CurvePerverseOriginGenericConeStatement.{u}) (M : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hM : letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj M)) :
    (originLisseInput k ℓ).essImage ((originShiftedGenericCone k ℓ).obj M) := by
  let N := localFourierOriginRestriction ℓ M
  have h := isIso_originSectionsRestriction k ℓ N
  obtain ⟨V, ⟨e⟩⟩ := hdeg k ℓ M hM h
  let S := shiftFunctor DΛ[η₀] (-1 : ℤ)
  let eShift := (shiftFunctorAdd' DΛ[η₀] (1 : ℤ) (-1) 0 (by decide)).symm.app
    (localFourierInput ℓ V) ≪≫ (shiftFunctorZero DΛ[η₀] ℤ).app (localFourierInput ℓ V)
  exact ⟨V, ⟨(S.mapIso (traitSpecializationGenericConeIso Λ N h ≪≫ e) ≪≫ eShift).symm⟩⟩

variable {C : Type v} [Category.{w} C]

private instance : (originLisseInput k ℓ).Full := by
  change ((adicLisseSheaf ℓ η₀).ι ⋙ (adicSheafEquivCondensedMod ℓ η₀).functor ⋙
    DerivedCategory.singleFunctor _ 0).Full
  infer_instance

private instance : (originLisseInput k ℓ).Faithful := by
  change ((adicLisseSheaf ℓ η₀).ι ⋙ (adicSheafEquivCondensedMod ℓ η₀).functor ⋙
    DerivedCategory.singleFunctor _ 0).Faithful
  infer_instance

set_option maxHeartbeats 800000 in
/-- Given the degree of the perverse generic cone, the shifted specialization quotient lifts
naturally to lisse sheaves. The comparison on the third vertex uses the derived extension by
zero of the degree-zero lisse representative. -/
theorem exists_originSpecializationLisseLift (hdeg : CurvePerverseOriginGenericConeStatement.{u})
    (K : C ⥤ Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hK : ∀ X : C, letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj (K.obj X))) :
    ∃ (V : C ⥤ LocalFourierEndLisse k ℓ .zero)
      (_ : V ⋙ originLisseInput k ℓ ≅ K ⋙ originShiftedGenericCone k ℓ)
      (q : K ⋙ originTraitShiftedRestriction k ℓ ⟶ V ⋙ originZeroExtensionInput k ℓ),
      ∀ X : C, ∃ (P : DΛ[Spec (.of k)])
        (a : L((b₀)^*⟦Λ⟧).obj P ⟶ (K ⋙ originTraitShiftedRestriction k ℓ).obj X)
        (c : (V ⋙ originZeroExtensionInput k ℓ).obj X ⟶ (L((b₀)^*⟦Λ⟧).obj P) ⟦(1 : ℤ)⟧),
        Triangle.mk a (q.app X) c ∈ distTriang _ := by
  let H := K ⋙ localFourierSourceRestriction ℓ .zeroInfinity
  let G := traitSpecializationGenericConeFunctor (k := k) Λ
  let W := traitSpecializationCounitCone (k := k) Λ
  let J := D((j₀)_!open⟦Λ⟧)
  let S := shiftFunctor DΛ[T₀] (-1 : ℤ)
  let FG := K ⋙ originShiftedGenericCone k ℓ
  let he (X : C) := originShiftedGenericCone_mem_essImage k ℓ hdeg (K.obj X) (hK X)
  let V := Functor.essImage.liftFunctor FG (originLisseInput k ℓ) he
  let e : V ⋙ originLisseInput k ℓ ≅ FG :=
    Functor.essImage.liftFunctorCompIso FG (originLisseInput k ℓ) he
  let i : V ⋙ originZeroExtensionInput k ℓ ≅ H ⋙ W.functor ⋙ S :=
    (Functor.associator V (originLisseInput k ℓ) J).symm ≪≫
      Functor.isoWhiskerRight e J ≪≫
      Functor.isoWhiskerLeft (H ⋙ G) (J.commShiftIso (-1 : ℤ)) ≪≫
      Functor.isoWhiskerLeft H (Functor.isoWhiskerRight (originConeExtensionIso k ℓ) S)
  let t : K ⋙ originTraitShiftedRestriction k ℓ ⟶ H ⋙ W.functor ⋙ S :=
    (-1 : ℤ).negOnePow • Functor.whiskerLeft H (Functor.whiskerRight W.mor₂ S)
  refine ⟨V, e, t ≫ i.inv, fun X => ?_⟩
  let M := H.obj X
  let P := R((b₀)_*⟦Λ⟧).obj M
  let T := W.triangle M
  let TS := (Triangle.shiftFunctor DΛ[T₀] (-1 : ℤ)).obj T
  let e₁ : L((b₀)^*⟦Λ⟧).obj (P⟦(-1 : ℤ)⟧) ≅ TS.obj₁ :=
    (L((b₀)^*⟦Λ⟧).commShiftIso (-1 : ℤ)).app P
  let e₃ : (V ⋙ originZeroExtensionInput k ℓ).obj X ≅ TS.obj₃ := i.app X
  exact ⟨P⟦(-1 : ℤ)⟧, transport_distinguished_triangle TS
    (Triangle.shift_distinguished T (W.triangle_distinguished M) (-1)) e₁ e₃⟩

end Langlands.Henniart.Laumon
