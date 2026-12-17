import Langlands.Ngo.Counting.CompactFrobeniusStalk
import Langlands.Ngo.Counting.CompactFrobeniusAdic
import Langlands.Ngo.Counting.CompactFrobeniusSections
import Langlands.Ngo.Counting.CompactFrobenius
import Langlands.Geometry.LambdaAdicWeilPointCohomology
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelUpperStarUnit

/-! # Geometric Frobenius on cohomology with compact support -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Geometry.LambdaAdicWeilSheaf
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Counting

universe u

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [-instance] ProEtale.ModuleRingedComparison.internalPullMonoidal
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

namespace FrobeniusComparison

private lemma linear_conjugate {R : Type*} [Ring R] {V W : ModuleCat R} {f : V ⟶ V} {g : W ⟶ W}
    (a : Conjugate f g) : ∃ e : V ≃ₗ[R] W, ∀ v, e (f v) = g (e v) := by
  obtain ⟨e, he⟩ := a
  exact ⟨e.toLinearEquiv, fun v ↦ congrArg (fun p : V ⟶ W ↦ p v) he⟩

private lemma conjugate_linear {R : Type*} [Ring R] {V W : ModuleCat R} {f : V ⟶ V} {g : W ⟶ W}
    (e : V ≃ₗ[R] W) (he : ∀ v, e (f v) = g (e v)) : Conjugate f g :=
  ⟨e.toModuleIso, ModuleCat.hom_ext (LinearMap.ext he)⟩

private lemma conjugate_map {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (a : F ≅ G) {V : C} (f : V ⟶ V) : Conjugate (F.map f) (G.map f) :=
  ⟨a.app V, a.hom.naturality f⟩

section Unit

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}
local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private def unitIso {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    (Z : Over (Spec (.of k))) [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (hU : IsAdicLisseSheaf (AdicSheaf.unit ℓ Z.left)) :
    𝟙_ (Dᵇc(Z.left)⟦Λ⟧) ≅ WeilComplex.boundedConstructibleOfLisse hU := by
  let C := CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z.left) Ab.{u + 1})
    (condensedRingObj Λ Z.left)
  let a : 𝟙_ (DerivedCategory C) ≅ (DerivedCategory.singleFunctor C 0).obj (𝟙_ C) :=
    asIso (Functor.LaxMonoidal.ε (DerivedCategory.Qh (C := C))) ≪≫
      (DerivedCategory.quotientCompQhIso C).app (𝟙_ (CochainComplex C ℤ)) ≪≫
      (DerivedCategory.singleFunctorIsoCompQ C 0).symm.app (𝟙_ C)
  exact ObjectProperty.isoMk _ (a ≪≫
    (DerivedCategory.singleFunctor C 0).mapIso (adicSheafEquivCondensedModTensorUnitIso ℓ Z.left).symm)

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]

private def compactHomologyIso (hU : IsAdicLisseSheaf (AdicSheaf.unit ℓ X)) (i : ℤ) :
    (DerivedCategory.homologyFunctor _ i).obj (compactUnit ℓ (WeilComplex.overSpec (k₀ := k) X)).obj ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of k))).functor.obj
        (WeilComplex.lowerShriekHomologyAdicOfLisse (k₀ := k) hU i) :=
  (DerivedCategory.homologyFunctor _ i).mapIso ((boundedConstructible _).ι.mapIso
    ((boundedConstructibleLowerShriek ℓ (toPoint (WeilComplex.overSpec (k₀ := k) X))).mapIso
      (unitIso (WeilComplex.overSpec (k₀ := k) X) hU))) ≪≫
    (adicSheafEquivCondensedMod ℓ (Spec (.of k))).counitIso.symm.app
      (WeilComplex.lowerShriekHomologyOfLisse (k₀ := k) hU i)

end Unit

-- Keep the scheme argument outside the global sections construction when
-- specializing from a general separably closed field to an algebraic closure.
private def matchesGalois {ℓ : ℕ} [Fact ℓ.Prime] {V : ModuleCat.{u + 1} (PadicAlgCl ℓ)}
    (f : V ⟶ V) {S Y : Scheme.{u}} (s : S ⟶ S) (p : S ⟶ Y) (h : s ≫ p = p)
    (H : AdicSheaf ℓ Y) : Prop :=
  Conjugate f ((WeilCoefficients.toModuleCat ℓ).map (galoisGlobalSections s p h H))

section Sections

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {Ω : Type u} [Field Ω] [Algebra k Ω] [Fact (ringChar Ω).Prime]
  [Fact (ringChar Ω ≠ ℓ)] [IsSepClosed Ω]
  {X : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (σ : Spec (.of Ω) ≅ Spec (.of Ω)) (x : Spec (.of Ω) ⟶ X.left)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private theorem sections_comparison (hx : x ≫ (Iso.refl X).hom.left = σ.hom ≫ x)
    (h : σ.hom ≫ x = x) (hσ : σ.inv = Spec.map (powCardPowRingHom k Ω 1))
    (hxk : x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    (t : RationalPoint ((geometricBaseChange k Ω).obj X))
    (ht : t ≫ baseChangeModelFrobenius Ω X 1 (Iso.refl X).hom = t)
    (et : t = geometricBaseChangePoint x hxk)
    (A : Dᵇc(X.left)⟦Λ⟧) (i : ℤ) (H : AdicSheaf ℓ X.left)
    (e : (DerivedCategory.homologyFunctor _ i).obj A.obj ≅
      (adicSheafEquivCondensedMod ℓ X.left).functor.obj H) :
    matchesGalois ((pointSections ℓ Ω ⋙ WeilCoefficients.toModuleCat ℓ).map
      ((DerivedCategory.homologyFunctor _ i).map
        ((weilStalk ℓ _ t ht).obj
          ((weilGeometricBaseChange Ω ℓ X 1 (Iso.refl _).hom).obj
            (WeilBoundedConstructible.ofId ℓ A))).frobenius.hom.hom))
      σ.hom x h H := by
  subst t
  rw [Subsingleton.elim ht
    ((geometricBaseChangePoint_comp_modelFrobenius_eq_iff x hxk 1 (Iso.refl X).hom σ hσ).2 hx)]
  obtain ⟨g, hg, hv⟩ := stalkSectionsComparison ℓ (X := X) σ x hx h hσ hxk A i _ e
  obtain ⟨b, hb⟩ := condensed_sections_comparison σ.hom x h H g hv
  exact (Conjugate.map (pointSections ℓ Ω ⋙ WeilCoefficients.toModuleCat ℓ) hg).trans
    (conjugate_linear b hb)

end Sections

section Point

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "kbar" => AlgebraicClosure k
local notation "σ" => Iso.hom (geometricFrobeniusField k)
local notation "x" => specAlgebraicClosure k
private theorem pointSquare : x ≫ (Iso.refl (point k)).hom.left = σ ≫ x := by
  rw [geometricFrobeniusField_hom_comp_specAlgebraicClosure, Iso.refl_hom, Over.id_left]
  exact Category.comp_id _

variable [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]

private theorem point_comparison (A : Dᵇc((point k).left)⟦Λ⟧) (i : ℤ)
    (H : AdicSheaf ℓ (point k).left) (e : (DerivedCategory.homologyFunctor _ i).obj A.obj ≅
      (adicSheafEquivCondensedMod ℓ (point k).left).functor.obj H) :
    matchesGalois ((pointSections ℓ kbar ⋙ WeilCoefficients.toModuleCat ℓ).map
      ((DerivedCategory.homologyFunctor _ i).map
        ((weilStalk ℓ _ _ (pointLift_fixed k)).obj
          ((weilGeometricBaseChange kbar ℓ (point k) 1 (Iso.refl _).hom).obj
            (WeilBoundedConstructible.ofId ℓ A))).frobenius.hom.hom))
      σ x (geometricFrobeniusField_hom_comp_specAlgebraicClosure k) H := by
  have hσ : (geometricFrobeniusField k).inv = Spec.map (powCardPowRingHom k kbar 1) := by
    simpa only [zero_add, Iso.pow_one] using (geometricFrobeniusField_pow_inv (k := k) 0)
  have a := sections_comparison ℓ (X := point k) (geometricFrobeniusField k) x (pointSquare k)
    (geometricFrobeniusField_hom_comp_specAlgebraicClosure k) hσ (Category.comp_id _)
    (pointLift k) (pointLift_fixed k) rfl A i H e
  exact a

private theorem compact_conjugate (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (i : ℤ) (H : AdicSheaf ℓ (Spec (.of k)))
    (e : (DerivedCategory.homologyFunctor _ i).obj (compactUnit ℓ X).obj ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of k))).functor.obj H) :
    Conjugate ((gradedHom ℓ kbar (-i)).map
      (compactUnitMap ℓ (baseChangeModelFrobenius kbar X 1 (Iso.refl X).hom)).hom)
      ((WeilCoefficients.toModuleCat ℓ).map (galoisGlobalSections σ x
        (geometricFrobeniusField_hom_comp_specAlgebraicClosure k) H)) := by
  have a := point_comparison ℓ k (compactUnit ℓ X) i H e
  have b := Conjugate.map (pointSections ℓ kbar ⋙ WeilCoefficients.toModuleCat ℓ)
    (compactHomologyConjugate ℓ X i)
  refine (conjugate_map (gradedHomIsoPointSections ℓ kbar i) _).trans ?_
  unfold matchesGalois at a
  exact b.trans a

end Point

private lemma compose {R : Type*} [Ring R] {V W : ModuleCat R} {T : Type*} [AddCommGroup T]
    [Module R T] {f : V ⟶ V} {g : W ⟶ W} (t : T → T) (h : Conjugate f g)
    (h' : ∃ b : W ≃ₗ[R] T, ∀ v, b (g v) = t (b v)) :
    ∃ e : V ≃ₗ[R] T, ∀ v, e (f v) = t (e v) := by
  obtain ⟨a, ha⟩ := linear_conjugate h
  obtain ⟨b, hb⟩ := h'
  exact ⟨a.trans b, fun v ↦ (congrArg b (ha v)).trans (hb (a v))⟩

private theorem comparison {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))] (i : ℤ) :
    let X := WeilComplex.overSpec (k₀ := k) Y
    let H := (WeilSheaf.adicConstant k ℓ Y).compactlySupportedCohomology i
    ∃ e : compactGroup ℓ ((geometricBaseChange k (AlgebraicClosure k)).obj X) i ≃ₗ[PadicAlgCl ℓ]
      H.carrier, ∀ v, e (compactFrobenius ℓ X i v) = H.frobeniusEnd (e v) := by
  intro X H
  have hU : IsAdicLisseSheaf (AdicSheaf.unit ℓ Y) :=
    isAdicLisseSheaf_adicConstantSheaf _
  exact compose H.frobeniusEnd (compact_conjugate ℓ k X i
    (WeilComplex.lowerShriekHomologyAdicOfLisse (k₀ := k) hU i)
    (compactHomologyIso (k := k) hU i)) (adic_globalSections_comparison (k := k) hU i)

end FrobeniusComparison

open FrobeniusComparison

/-- The pullback by model Frobenius and the action of geometric Frobenius on
compactly supported cohomology of the constant Weil sheaf agree under a linear
equivalence in every degree. -/
theorem compactFrobenius_comparison : CompactFrobeniusStatement.{u} := by
  intro ℓ _ k _ _ _ _ _ _ X _ _ _ i
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  let : IsSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated X.hom)
  let : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType X.hom)
  let : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  exact comparison (k := k) (ℓ := ℓ) X.left i

end Langlands.Ngo.Counting
