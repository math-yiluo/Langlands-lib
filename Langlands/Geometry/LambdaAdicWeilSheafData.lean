import Langlands.Geometry.LambdaAdicWeilSheafCocycle
import Langlands.Geometry.EtaleAbsoluteFrobeniusAdditivity

/-! # Weil sheaf data from a lisse ℓ-adic sheaf realizing a lisse reduction system

This file proves `WeilSheafDataOfLatticeStatement` (`weilSheafDataOfLattice`): if the realization
of the pulled-back lisse reduction system `S = L ⋙ p^*` on the geometric fibre `X̄` is isomorphic
to a lisse ℓ-adic sheaf `F₀` on `X̄` placed in degree zero, then `F₀` carries a Weil structure
(Deligne, *La conjecture de Weil II*, 1.1.14) for which the realized Frobenius structures of `S`
agree with the derived Weil structures of the resulting Weil sheaf, for every lift of every
positive Frobenius power: Weil sheaf data `WeilSheafData X₀ D L` exist.

The Weil structure is read off from the realized Frobenius correspondence for the canonical lift
`fibreFrobeniusLift k X₀ 1` in degree zero (`frobeniusStructure`, `weilSheafOf`). Coherence for all
powers follows by induction from `j = 1` (`frobeniusCoherent_of_one`), writing a lift of the
`(j + 1)`-st power as `Φ ≫ Fj` and pasting:
* the Frobenius coefficients of the system (`fibreFrobeniusCoefficient_comp`, from
  `EtaleFrobeniusCorrespondenceLefschetz.frobeniusCoefficient_comp`);
* the realized pullback coefficients (`pullbackCoefficient_comp`, from
  `RealizationData.pullbackComp`);
* the derived Weil structures (`derivedFrobeniusIso_comp`, the Weil cocycle).
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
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

noncomputable local instance (priority := 30000) adicDerivedData {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

section Lift

variable (k : Type u) [Field k] [Finite k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))]

/-- The `j`-th power `Φʲ` of the scheme Frobenius `Φ = Φ₀ × 𝟙` of the geometric fibre, a morphism
over `k̄` lifting `Φ₀ʲ`. -/
def fibreFrobeniusLift (j : ℕ) : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base :=
  Over.homMk (End.asHom (End.of (X₀ ↘ Spec (.of k)).geometricFiberFrobenius ^ j)) (by
    have h1 : (X₀ ↘ Spec (.of k)).geometricFiberFrobenius ≫
        (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure =
        (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure ≫ 𝟙 _ := by
      rw [Category.comp_id,
        (X₀ ↘ Spec (.of k)).geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure]
    have h2 := End.asHom_pow_comp_eq_comp_asHom_pow h1 j
    have h3 : End.asHom (End.of (𝟙 (Spec (.of (AlgebraicClosure k)))) ^ j) = 𝟙 _ := by
      change End.asHom ((1 : End (Spec (.of (AlgebraicClosure k)))) ^ j) = 𝟙 _
      rw [one_pow]
      rfl
    change _ ≫ (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure =
      (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure
    rw [h2, h3, Category.comp_id])

theorem fibreFrobeniusLift_comp_proj (j : ℕ) :
    (fibreFrobeniusLift k X₀ j).left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j) :=
  End.asHom_pow_comp_eq_comp_asHom_pow
    (X₀ ↘ Spec (.of k)).geometricFiberFrobenius_comp_geometricFiberProj j

theorem fibreFrobeniusLift_left_eq' (j : ℕ) :
    (fibreFrobeniusLift k X₀ j).left =
      fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom :=
  fibreFrobeniusLift_left_eq X₀ j _ (fibreFrobeniusLift_comp_proj k X₀ j)

variable {k X₀} in
/-- Every lift of the `j`-th Frobenius power of the form `F ≫ Frʲ` is `Φʲ`. -/
theorem eq_fibreFrobeniusLift {j : ℕ}
    {Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base}
    (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    Fj = fibreFrobeniusLift k X₀ j :=
  Over.OverMorphism.ext (hFr.trans (fibreFrobeniusLift_left_eq' k X₀ j).symm)

end Lift

/-- Cancellation in a composite through a fully faithful functor. -/
theorem trans_mapIso_trans_preimageIso {C D : Type*} [Category C] [Category D] {E : C ⥤ D}
    (hE : E.FullyFaithful) {A B G : C} {W X : D} (u : W ≅ X) (a : X ≅ E.obj A) (κ : A ≅ B)
    (c : W ≅ E.obj G) :
    u ≪≫ a ≪≫ E.mapIso (κ ≪≫ hE.preimageIso ((E.mapIso κ).symm ≪≫ a.symm ≪≫ u.symm ≪≫ c)) =
      c := by
  ext
  simp


section Cocycle

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K]
  [Algebra 𝒪 K] {P : CoefficientPresentation ℓ 𝒪 K}
  {Ω : Type u} [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

/-- The realized map of a pasted coefficient is the pasting of the realized maps
(`RealizationData.pullbackComp` and the naturality of `RealizationData.pullbackIso`). -/
theorem pullbackCoefficient_comp (D : RealizationData P (Ω := Ω))
    {X Y Z : SeparatedFiniteType Ω} (f : Z.base ⟶ Y.base) (g : Y.base ⟶ X.base)
    {S : LisseSystems 𝒪 X.base.left} {T : LisseSystems 𝒪 Y.base.left}
    {U : LisseSystems 𝒪 Z.base.left}
    (cg : (D.pull g.left).obj S ⟶ T) (cf : (D.pull f.left).obj T ⟶ U) :
    D.pullbackCoefficient (f ≫ g)
        (ObjectProperty.homMk
            (Y := (systemPullback f.left (D.preservesLisse f.left)).obj
              ((systemPullback g.left (D.preservesLisse g.left)).obj S))
            (Functor.whiskerLeft S.obj (inverseImageComp 𝒪 g.left f.left).inv ≫
              (Functor.associator S.obj (inverseImage g.left 𝒪) (inverseImage f.left 𝒪)).inv) ≫
          (D.pull f.left).map cg ≫ cf) =
      (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g).hom.app
          ((D.realize X).obj S) ≫
        (ordinaryPullback ℓ f).map (D.pullbackCoefficient g cg) ≫ D.pullbackCoefficient f cf := by
  have hc := D.pullbackComp f g S
  have hn := (D.pullbackIso f).hom.naturality cg
  simp only [Functor.comp_map] at hn
  simp only [RealizationData.pullbackCoefficient, RealizationData.realize, RealizationData.pull,
    Functor.map_comp, Category.assoc] at hc hn ⊢
  rw [reassoc_of% hc, reassoc_of% hn]

end Cocycle

/-- Whiskering a pasting of natural transformations `P ⋙ B ⟶ P` by a functor `L`. -/
theorem associator_hom_whiskerLeft_pasting {J C E : Type*} [Category J] [Category C]
    [Category E] (L : J ⥤ C) (P : C ⥤ E) (A Q B : E ⥤ E) (c : A ⋙ Q ≅ B) (y : P ⋙ A ⟶ P)
    (z : P ⋙ Q ⟶ P) (x : P ⋙ B ⟶ P)
    (hx : x = Functor.whiskerLeft P c.inv ≫ (Functor.associator P A Q).inv ≫
      Functor.whiskerRight y Q ≫ z) :
    (Functor.associator L P B).hom ≫ Functor.whiskerLeft L x =
      (Functor.whiskerLeft (L ⋙ P) c.inv ≫ (Functor.associator (L ⋙ P) A Q).inv) ≫
        Functor.whiskerRight ((Functor.associator L P A).hom ≫ Functor.whiskerLeft L y) Q ≫
        (Functor.associator L P Q).hom ≫ Functor.whiskerLeft L z := by
  subst hx
  ext n
  simp

section Construction

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))]
  {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
  {P : CoefficientPresentation ℓ 𝒪 K}

omit [Fact (ringChar k ≠ ℓ)] in
/-- The Frobenius coefficient for `Φ ≫ Fj` is the pasting of those for `Φ` and `Fj`. -/
theorem fibreFrobeniusCoefficient_comp (D : RealizationData P (Ω := AlgebraicClosure k))
    (L : LisseSystems 𝒪 X₀) (j : ℕ)
    (Φ Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (h1 : Φ.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ 1))
    (hj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
    (hs : (Φ ≫ Fj).left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ (j + 1))) :
    fibreFrobeniusCoefficient X₀ D L (j + 1) (Φ ≫ Fj) hs =
      ObjectProperty.homMk
          (Y := (systemPullback Φ.left (D.preservesLisse Φ.left)).obj
            ((systemPullback Fj.left (D.preservesLisse Fj.left)).obj (fibreSystem X₀ D L)))
          (Functor.whiskerLeft (fibreSystem X₀ D L).obj
              (inverseImageComp 𝒪 Fj.left Φ.left).inv ≫
            (Functor.associator (fibreSystem X₀ D L).obj (inverseImage Fj.left 𝒪)
              (inverseImage Φ.left 𝒪)).inv) ≫
        (D.pull Φ.left).map (fibreFrobeniusCoefficient X₀ D L j Fj hj) ≫
        fibreFrobeniusCoefficient X₀ D L 1 Φ h1 := by
  have key : frobeniusCoefficient (𝒪 := 𝒪) (X₀ ↘ Spec (.of k))
      (X₀ ↘ Spec (.of k)).geometricFiberProj (Φ ≫ Fj).left (j + 1) hs =
      Functor.whiskerLeft (inverseImage (X₀ ↘ Spec (.of k)).geometricFiberProj 𝒪)
          (inverseImageComp 𝒪 Fj.left Φ.left).inv ≫
        (Functor.associator (inverseImage (X₀ ↘ Spec (.of k)).geometricFiberProj 𝒪)
          (inverseImage Fj.left 𝒪) (inverseImage Φ.left 𝒪)).inv ≫
        Functor.whiskerRight (frobeniusCoefficient (𝒪 := 𝒪) (X₀ ↘ Spec (.of k))
          (X₀ ↘ Spec (.of k)).geometricFiberProj Fj.left j hj) (inverseImage Φ.left 𝒪) ≫
        frobeniusCoefficient (𝒪 := 𝒪) (X₀ ↘ Spec (.of k))
          (X₀ ↘ Spec (.of k)).geometricFiberProj Φ.left 1 h1 :=
    frobeniusCoefficient_comp (𝒪 := 𝒪) (X₀ ↘ Spec (.of k))
      (X₀ ↘ Spec (.of k)).geometricFiberProj Φ.left Fj.left j h1 hj hs
  have hpull : ∀ {S T : LisseSystems 𝒪 (geometricFibre k X₀).base.left} (φ : S ⟶ T),
      ((D.pull Φ.left).map φ).hom = Functor.whiskerRight φ.hom (inverseImage Φ.left 𝒪) :=
    fun _ ↦ rfl
  apply ObjectProperty.hom_ext
  simp only [fibreFrobeniusCoefficient, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.homMk_hom, hpull]
  exact associator_hom_whiskerLeft_pasting L.obj
    (inverseImage (X₀ ↘ Spec (.of k)).geometricFiberProj 𝒪) (inverseImage Fj.left 𝒪)
    (inverseImage Φ.left 𝒪) _ (inverseImageComp 𝒪 Fj.left Φ.left) _ _ _ key

/-- The Weil structure of the derived carrier for `Φ ≫ Fj` is the pasting of those for `Φ` and
`Fj`. -/
theorem derivedFrobeniusIso_comp (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
      (condensedCarrier F)) (j : ℕ)
    (Φ Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (h1 : Φ.left = fibreAbsoluteFrobenius k X₀ 1 ≫ (fibreGaloisFrobenius k X₀ 1).hom)
    (hj : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    (hs : (Φ ≫ Fj).left =
      fibreAbsoluteFrobenius k X₀ (j + 1) ≫ (fibreGaloisFrobenius k X₀ (j + 1)).hom) :
    (derivedFrobeniusIso F hF (j + 1) (Φ ≫ Fj) hs).hom =
      (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ Φ Fj).hom.app
          (derivedCarrier F hF) ≫
        (ordinaryPullback ℓ Φ).map (derivedFrobeniusIso F hF j Fj hj).hom ≫
        (derivedFrobeniusIso F hF 1 Φ h1).hom :=
  derivedFrobeniusIso_comp_hom F hF j Φ Fj h1 hj hs

end Construction

section Induction

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))]
  {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
  {P : CoefficientPresentation ℓ 𝒪 K}
  (D : RealizationData P (Ω := AlgebraicClosure k)) (L : LisseSystems 𝒪 X₀)
  (F : WeilSheaf k ℓ X₀)
  (hF : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
    (condensedCarrier F))
  (e : (D.realize (geometricFibre k X₀)).obj (fibreSystem X₀ D L) ≅ derivedCarrier F hF)

/-- The coherence `frobenius` of `WeilSheafData` at one lift. -/
def FrobeniusCoherent (j : ℕ) (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
    (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) : Prop :=
  D.pullbackCoefficient Fj (fibreFrobeniusCoefficient X₀ D L j Fj hFj) =
    (ordinaryPullback ℓ Fj).map e.hom ≫ (derivedFrobeniusIso F hF j Fj hFr).hom ≫ e.inv

/-- The coherence for `Φ` and `Fj` gives the coherence for `Φ ≫ Fj`. -/
theorem frobeniusCoherent_comp (j : ℕ)
    (Φ Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (h1 : Φ.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ 1))
    (hj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
    (hs : (Φ ≫ Fj).left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ (j + 1)))
    (r1 : Φ.left = fibreAbsoluteFrobenius k X₀ 1 ≫ (fibreGaloisFrobenius k X₀ 1).hom)
    (rj : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    (rs : (Φ ≫ Fj).left =
      fibreAbsoluteFrobenius k X₀ (j + 1) ≫ (fibreGaloisFrobenius k X₀ (j + 1)).hom)
    (c1 : FrobeniusCoherent D L F hF e 1 Φ h1 r1)
    (cj : FrobeniusCoherent D L F hF e j Fj hj rj) :
    FrobeniusCoherent D L F hF e (j + 1) (Φ ≫ Fj) hs rs := by
  unfold FrobeniusCoherent at c1 cj ⊢
  rw [fibreFrobeniusCoefficient_comp D L j Φ Fj h1 hj hs, pullbackCoefficient_comp, c1, cj,
    derivedFrobeniusIso_comp F hF j Φ Fj r1 rj rs]
  have hn := (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ Φ Fj).hom.naturality
    e.hom
  simp only [Functor.comp_map] at hn
  simp only [Functor.map_comp, Category.assoc]
  rw [← (ordinaryPullback ℓ Φ).map_comp_assoc e.inv e.hom, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, reassoc_of% hn]

/-- The coherence at every lift of every positive power, from the coherence at `j = 1`. -/
theorem frobeniusCoherent_of_one
    (c1 : ∀ (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
      (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
        (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
          End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ 1))
      (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ 1 ≫ (fibreGaloisFrobenius k X₀ 1).hom),
      FrobeniusCoherent D L F hF e 1 Fj hFj hFr) :
    ∀ (j : ℕ), 0 < j →
      ∀ (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
        (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
          (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
            End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
        (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom),
        FrobeniusCoherent D L F hF e j Fj hFj hFr := by
  intro j hj
  induction j with
  | zero => exact absurd hj (lt_irrefl 0)
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · exact c1
    · intro Fj hFj hFr
      have heq : Fj = fibreFrobeniusLift k X₀ 1 ≫ fibreFrobeniusLift k X₀ j := by
        rw [eq_fibreFrobeniusLift hFr]
        apply Over.OverMorphism.ext
        change End.asHom (End.of (X₀ ↘ Spec (.of k)).geometricFiberFrobenius ^ (j + 1)) =
          End.asHom (End.of (X₀ ↘ Spec (.of k)).geometricFiberFrobenius ^ 1) ≫
            End.asHom (End.of (X₀ ↘ Spec (.of k)).geometricFiberFrobenius ^ j)
        rw [pow_succ, End.mul_asHom, pow_one]
      subst heq
      exact frobeniusCoherent_comp D L F hF e j _ _ (fibreFrobeniusLift_comp_proj k X₀ 1)
        (fibreFrobeniusLift_comp_proj k X₀ j) hFj (fibreFrobeniusLift_left_eq' k X₀ 1)
        (fibreFrobeniusLift_left_eq' k X₀ j) hFr
        (c1 _ _ _) (ih hj' _ _ _)

end Induction

section Structure

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))]
  {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
  {P : CoefficientPresentation ℓ 𝒪 K}
  (D : RealizationData P (Ω := AlgebraicClosure k)) (L : LisseSystems 𝒪 X₀)
  (F₀ : AdicSheaf ℓ (geometricFibre k X₀).base.left)
  (hc : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
    ((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F₀))
  (e : (D.realize (geometricFibre k X₀)).obj (fibreSystem X₀ D L) ≅ adicDerivedCarrier k X₀ F₀ hc)

instance isIso_fibreFrobeniusCoefficient (j : ℕ)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j)) :
    IsIso (fibreFrobeniusCoefficient X₀ D L j Fj hFj) := by
  have : IsIso ((ObjectProperty.ι _).map (fibreFrobeniusCoefficient X₀ D L j Fj hFj)) := by
    change IsIso ((Functor.associator L.obj
        (inverseImage (X₀ ↘ Spec (.of k)).geometricFiberProj 𝒪) (inverseImage Fj.left 𝒪)).hom ≫
      Functor.whiskerLeft L.obj (frobeniusCoefficient (𝒪 := 𝒪) (X₀ ↘ Spec (.of k))
        (X₀ ↘ Spec (.of k)).geometricFiberProj Fj.left j hFj))
    unfold frobeniusCoefficient
    infer_instance
  exact isIso_of_fully_faithful (ObjectProperty.ι _) _

/-- The realized Frobenius correspondence `ψ₁ : L Φ^* R ≅ R` of `S` for `j = 1`. -/
def realizedFrobenius :
    (ordinaryPullback ℓ (fibreFrobeniusLift k X₀ 1)).obj
        ((D.realize (geometricFibre k X₀)).obj (fibreSystem X₀ D L)) ≅
      (D.realize (geometricFibre k X₀)).obj (fibreSystem X₀ D L) :=
  (D.pullbackIso (fibreFrobeniusLift k X₀ 1)).app (fibreSystem X₀ D L) ≪≫
    (D.realize (geometricFibre k X₀)).mapIso
      (asIso (fibreFrobeniusCoefficient X₀ D L 1 (fibreFrobeniusLift k X₀ 1)
        (fibreFrobeniusLift_comp_proj k X₀ 1)))

/-- `ψ₁` read on the lisse sheaf in degree zero through `e` and `singlePullbackIso`. -/
def degreeZeroFrobenius :
    (⟨(DerivedCategory.singleFunctor _ 0).obj
        ((upperStar (Profinite.padicAlgClRingObj ℓ) (fibreFrobeniusLift k X₀ 1).left).obj
          ((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F₀)),
      boundedConstructible_singleFunctor_obj _ _ 0 _
        (IsConstructibleModuleObject.upperStar _ (fibreFrobeniusLift k X₀ 1).left hc)⟩ :
        Realized ℓ (geometricFibre k X₀).base.left) ≅ adicDerivedCarrier k X₀ F₀ hc :=
  (singlePullbackIso _ hc (fibreFrobeniusLift k X₀ 1)).symm ≪≫
    (ordinaryPullback ℓ (fibreFrobeniusLift k X₀ 1)).mapIso e.symm ≪≫
    realizedFrobenius D L ≪≫ e

/-- The isomorphism `Φ^* E(F₀) ≅ E(F₀)` of modules whose placement in degree zero is
`degreeZeroFrobenius`. -/
def moduleFrobenius :
    (upperStar (Profinite.padicAlgClRingObj ℓ) (fibreFrobeniusLift k X₀ 1).left).obj
        ((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F₀) ≅
      (adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F₀ :=
  (Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor _ 0)).preimageIso
    ((ProEtale.boundedConstructible _).ι.mapIso (degreeZeroFrobenius D L F₀ hc e))

/-- The Weil structure in the condensed model: `Fr^* E(F₀) ≅ Φ^* E(F₀) ≅ E(F₀)`. -/
def condensedFrobenius :
    (upperStar (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ 1).hom).obj
        ((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F₀) ≅
      (adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F₀ :=
  ((fibreFrobeniusPullbackIso 1 (fibreFrobeniusLift k X₀ 1)
      (fibreFrobeniusLift_left_eq' k X₀ 1)).app _).symm ≪≫ moduleFrobenius D L F₀ hc e

/-- The Weil structure `Fr^* F₀ ≅ F₀` (pushforward along `Fr⁻¹`) of the Weil sheaf. -/
def frobeniusStructure : (WeilSheaf.frobeniusPullback k ℓ X₀).obj F₀ ≅ F₀ :=
  (adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).fullyFaithfulFunctor.preimageIso
    (((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.mapIso
        (frobeniusPowOneComparison k X₀ F₀)).symm ≪≫
      ((adicLowerStarCompCondensedModIso ℓ (fibreGaloisFrobenius k X₀ 1).inv).symm.app F₀).symm ≪≫
      ((upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ)
        (fibreGaloisFrobenius k X₀ 1)).app _).symm ≪≫
      condensedFrobenius D L F₀ hc e)

/-- The Weil sheaf with carrier `F₀` and the Weil structure `frobeniusStructure`. -/
def weilSheafOf (hF₀ : IsAdicLisseSheaf F₀) : WeilSheaf k ℓ X₀ :=
  ObjectProperty.FullSubcategory.mk
    (Endofunctor.IsoAlgebra.mk F₀ (frobeniusStructure D L F₀ hc e))
    hF₀.isAdicConstructibleSheaf

theorem condensedFrobeniusPowIso_one_of (F : WeilSheaf k ℓ X₀)
    (hc : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
      ((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F.obj.carrier))
    (e : (D.realize (geometricFibre k X₀)).obj (fibreSystem X₀ D L) ≅
      adicDerivedCarrier k X₀ F.obj.carrier hc)
    (h : F.obj.str = frobeniusStructure D L F.obj.carrier hc e) :
    condensedFrobeniusPowIso F 1 = condensedFrobenius D L F.obj.carrier hc e := by
  rw [condensedFrobeniusPowIso, frobeniusPowIso_one, h, frobeniusStructure]
  have := trans_mapIso_trans_preimageIso
    (adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).fullyFaithfulFunctor
    ((upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ 1)).app
      (condensedCarrier F))
    ((adicLowerStarCompCondensedModIso ℓ (fibreGaloisFrobenius k X₀ 1).inv).symm.app F.obj.carrier)
    (frobeniusPowOneComparison k X₀ F.obj.carrier) (condensedFrobenius D L F.obj.carrier hc e)
  exact this


theorem derivedFrobeniusIso_one_of (F : WeilSheaf k ℓ X₀)
    (hc : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
      ((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F.obj.carrier))
    (e : (D.realize (geometricFibre k X₀)).obj (fibreSystem X₀ D L) ≅
      adicDerivedCarrier k X₀ F.obj.carrier hc)
    (h : F.obj.str = frobeniusStructure D L F.obj.carrier hc e)
    (hFr : (fibreFrobeniusLift k X₀ 1).left =
      fibreAbsoluteFrobenius k X₀ 1 ≫ (fibreGaloisFrobenius k X₀ 1).hom) :
    derivedFrobeniusIso F hc 1 (fibreFrobeniusLift k X₀ 1) hFr =
      singlePullbackIso _ hc (fibreFrobeniusLift k X₀ 1) ≪≫
        degreeZeroFrobenius D L F.obj.carrier hc e := by
  rw [derivedFrobeniusIso, condensedFrobeniusPowIso_one_of D L F hc e h]
  congr 1
  rw [condensedFrobenius, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  ext
  simp [singleIso, moduleFrobenius]

theorem frobeniusCoherent_one_of (F : WeilSheaf k ℓ X₀)
    (hc : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
      ((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F.obj.carrier))
    (e : (D.realize (geometricFibre k X₀)).obj (fibreSystem X₀ D L) ≅
      adicDerivedCarrier k X₀ F.obj.carrier hc)
    (h : F.obj.str = frobeniusStructure D L F.obj.carrier hc e)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ 1))
    (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ 1 ≫ (fibreGaloisFrobenius k X₀ 1).hom) :
    FrobeniusCoherent D L F hc e 1 Fj hFj hFr := by
  obtain rfl := eq_fibreFrobeniusLift hFr
  unfold FrobeniusCoherent
  rw [derivedFrobeniusIso_one_of D L F hc e h hFr]
  simp [degreeZeroFrobenius, realizedFrobenius, RealizationData.pullbackCoefficient]

end Structure


theorem weilSheafOf_str {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}}
    [X₀.Over (Spec (.of k))]
    [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
    [IsSeparated (X₀ ↘ Spec (.of k))]
    {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
    {P : CoefficientPresentation ℓ 𝒪 K}
    (D : RealizationData P (Ω := AlgebraicClosure k)) (L : LisseSystems 𝒪 X₀)
    (F₀ : AdicSheaf ℓ (geometricFibre k X₀).base.left)
    (hc : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
      ((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F₀))
    (e : (D.realize (geometricFibre k X₀)).obj (fibreSystem X₀ D L) ≅
      adicDerivedCarrier k X₀ F₀ hc) (hF₀ : IsAdicLisseSheaf F₀) :
    (weilSheafOf D L F₀ hc e hF₀).obj.str = frobeniusStructure D L F₀ hc e :=
  Endofunctor.IsoAlgebra.mk_str _ _

/-- **The Weil sheaf data of a lisse reduction system realized by a lisse sheaf.** -/
theorem weilSheafDataOfLattice : WeilSheafDataOfLatticeStatement.{u, wX, wY, wR} := by
  intro k _ _ X₀ _ _ _ _ ℓ _ _ _ _ 𝒪 K _ _ _ _ P D L F₀ hF₀ hc e
  refine ⟨{ weilSheaf := weilSheafOf D.realization L F₀ hc e hF₀
            isLisse := hF₀
            constructible := hc
            iso := e
            frobenius := ?_ }⟩
  exact frobeniusCoherent_of_one D.realization L (weilSheafOf D.realization L F₀ hc e hF₀) hc e
    (frobeniusCoherent_one_of D.realization L (weilSheafOf D.realization L F₀ hc e hF₀) hc e
      (weilSheafOf_str D.realization L F₀ hc e hF₀))

end Langlands.Geometry.LambdaAdicWeilSheaf
