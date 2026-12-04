import Langlands.AlgebraicGeometry.CondensedArtinSchreierScalarChange
import WeilConjectures.AlgebraicGeometry.CanonicalFiniteCoefficientPullTensor
import WeilConjectures.Mathlib.CategoryTheory.Adjunction.MatesUnit
import WeilConjectures.SixFunctors.ProEtale.Comparison.LowerStarCoherence
import WeilConjectures.SixFunctors.ProEtale.Comparison.Linear
import WeilConjectures.SixFunctors.ProEtale.Comparison.Monoidal
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.Scalars
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarCompCoherence

/-!
# Dévissage of the Artin–Schreier projector across finite coefficient models

The direct-image comparison for finite coefficients identifies the two actions
by deck translations on the pushforward of the coefficient unit. The étale
character image then agrees with the condensed character image on the
pro-étale site because the two averaging operators use the same scalars.
-/

noncomputable section

universe u

set_option quotPrecheck false

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj
open CategoryTheory.Functor.LaxMonoidal
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.ProEtale

section Adjunction

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {L : A ⥤ B} {R : B ⥤ A} {L' : A' ⥤ B'} {R' : B' ⥤ A'}
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
  [L.Monoidal] [L'.Monoidal] {F : A ⥤ A'} {G : B ⥤ B'} [F.Monoidal] [G.Monoidal]

/-- Compatibility of adjunction units at the tensor unit and of the monoidal comparison
of pullbacks gives compatibility of the maps from the unit into its direct images. -/
private theorem map_unit_comp_pushforwardComparison
    (a : L ⊣ R) (a' : L' ⊣ R') (l : L ⋙ G ≅ F ⋙ L') [NatTrans.IsMonoidal l.hom]
    (r : R ⋙ F ⟶ G ⋙ R')
    (h : F.map (a.unit.app (𝟙_ A)) ≫ r.app (L.obj (𝟙_ A)) =
      a'.unit.app (F.obj (𝟙_ A)) ≫ R'.map (l.inv.app (𝟙_ A))) :
    ε F ≫ F.map (a.unit.app (𝟙_ A) ≫ R.map (Functor.Monoidal.εIso L).inv) ≫ r.app (𝟙_ B) ≫
        R'.map (Functor.Monoidal.εIso G).inv =
      a'.unit.app (𝟙_ A') ≫ R'.map (Functor.Monoidal.εIso L').inv := by
  simp only [Functor.map_comp, Category.assoc]
  have hn := r.naturality (Functor.Monoidal.εIso L).inv
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, reassoc_of% h, ← a'.unit_naturality_assoc (ε F)]
  simp only [← Functor.map_comp]
  congr 1
  congr 1
  have he := NatTrans.IsMonoidal.unit (τ := l.inv)
  simp only [Functor.LaxMonoidal.comp_ε, Category.assoc] at he
  apply (cancel_epi (ε L')).1
  rw [reassoc_of% he]
  change ε G ≫ G.map ((Functor.Monoidal.εIso L).hom) ≫
      G.map (Functor.Monoidal.εIso L).inv ≫ (Functor.Monoidal.εIso G).inv =
      (Functor.Monoidal.εIso L').hom ≫ (Functor.Monoidal.εIso L').inv
  rw [← G.map_comp_assoc, Iso.hom_inv_id, G.map_id, Category.id_comp,
    Iso.hom_inv_id]
  exact (Functor.Monoidal.εIso G).hom_inv_id

end Adjunction

section Intertwining

variable {C : Type*} [Category C] {M N P : C}

private theorem intertwine_of_comp_mono (i : M ≅ N) (v : N ⟶ P) [Mono v]
    (u : M ⟶ P) (hu : i.hom ≫ v = u) (a : M ⟶ M) (b : N ⟶ N) (c : P ⟶ P)
    (ha : a ≫ u = u ≫ c) (hb : b ≫ v = v ≫ c) :
    a ≫ i.hom = i.hom ≫ b := by
  apply (cancel_mono v).1
  simp only [Category.assoc, hu, hb, ← reassoc_of% hu, ha]

private theorem comp_eqToHom_of_heq {X Y : C} (h : X = Y) (f : X ⟶ X) (g : Y ⟶ Y)
    (hfg : HEq f g) : f ≫ eqToHom h = eqToHom h ≫ g := by
  subst h
  cases hfg
  simp

private def iso_preserved_images {A B : Type*} [Category A] [Category B] [Abelian A]
    [Abelian B] [Abelian C]
    (F : A ⥤ C) (G : B ⥤ C) {X : A} {Y : B} (a : X ⟶ X) (b : Y ⟶ Y)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i : F.obj X ≅ G.obj Y) (h : F.map a ≫ i.hom = i.hom ≫ G.map b) :
    F.obj (image a) ≅ G.obj (image b) :=
  let e : Arrow.mk (F.map a) ≅ Arrow.mk (G.map b) := Arrow.isoMk i i h.symm
  (PreservesImage.iso F a).symm ≪≫ im.mapIso e ≪≫ PreservesImage.iso G b

private theorem intertwine_weighted_sums {A B : Type*} [Category A] [Category B]
    [Preadditive A] [Preadditive B] [Preadditive C] {S R : Type*} [Semiring S] [Semiring R]
    [Linear S A] [Linear R B] [Linear R C]
    (F : A ⥤ C) (G : B ⥤ C) [F.Additive] [G.Additive] [G.Linear R]
    {X : A} {Y : B} (e : F.obj X ≅ G.obj Y) {I : Type*} (s : Finset I)
    (r : R →+* S) (w : I → R) (a : I → (X ⟶ X)) (b : I → (Y ⟶ Y))
    (hF : ∀ t (v : X ⟶ X), F.map (r t • v) = t • F.map v)
    (h : ∀ i, F.map (a i) ≫ e.hom = e.hom ≫ G.map (b i))
    (P : X ⟶ X) (Q : Y ⟶ Y)
    (hP : P = ∑ i ∈ s, r (w i) • a i) (hQ : Q = ∑ i ∈ s, w i • b i) :
    F.map P ≫ e.hom = e.hom ≫ G.map Q := by
  rw [hP, hQ, Functor.map_sum, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hF, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, h]

/-- An isomorphism out of `F.obj Y`, precomposed with the image under `F` of an equality
`X = Y`. -/
private def isoOfEqObj {A : Type*} [Category A] (F : A ⥤ C) {X Y : A} {Z : C}
    (i : F.obj Y ≅ Z) (h : X = Y) : F.obj X ≅ Z :=
  F.mapIso (eqToIso h) ≪≫ i

/-- Transport of an intertwining relation along `isoOfEqObj`. -/
private theorem isoOfEqObj_conj {A : Type*} [Category A] (F : A ⥤ C) {X Y : A} {Z : C}
    (i : F.obj Y ≅ Z) (h : X = Y) (a : X ⟶ X) (b : Y ⟶ Y) (c : Z ⟶ Z)
    (hab : a ≫ eqToHom h = eqToHom h ≫ b) (hb : F.map b ≫ i.hom = i.hom ≫ c) :
    F.map a ≫ (isoOfEqObj F i h).hom = (isoOfEqObj F i h).hom ≫ c := by
  simp only [isoOfEqObj, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
  rw [← F.map_comp_assoc, hab, F.map_comp_assoc, hb]

/-- An isomorphism `F.obj X ≅ G.obj Y` transported along equalities `X' = X` and `Y' = Y`. -/
private def isoOfEqObjs {A B : Type*} [Category A] [Category B] (F : A ⥤ C) (G : B ⥤ C)
    {X X' : A} {Y Y' : B} (i : F.obj X ≅ G.obj Y) (hX : X' = X) (hY : Y' = Y) :
    F.obj X' ≅ G.obj Y' :=
  F.mapIso (eqToIso hX) ≪≫ i ≪≫ G.mapIso (eqToIso hY.symm)

end Intertwining

section EtaleComparison

variable (R : Type (u + 1)) [CommRing R] {X Y Z : Scheme.{u}} (f : Y ⟶ X)

local notation "A" => ModuleCat R
local notation "ν" => comparisonUpperStar A
local notation "F" => ProEtale.lowerStar A
local notation "G" => Etale.lowerStar A

set_option synthInstance.maxSize 2048 in
private theorem isMonoidal_comparisonPush :
    NatTrans.IsMonoidal (lowerStarComparisonUpperStarBaseChange f A) := by
  have : NatTrans.IsMonoidal (comparisonAdjunction A Y).unit := inferInstance
  have : NatTrans.IsMonoidal (comparisonAdjunction A X).counit := inferInstance
  have : NatTrans.IsMonoidal (lowerStarCompComparisonLowerStarIso f A).inv := inferInstance
  unfold lowerStarComparisonUpperStarBaseChange
  simp only [mateEquiv, Equiv.coe_fn_symm_mk]
  infer_instance

private def comparisonPushUnitHom :
    (ν X).obj ((G f).obj (𝟙_ _)) ⟶ (F f).obj (𝟙_ _) :=
  (lowerStarComparisonUpperStarBaseChange f A).app (𝟙_ _) ≫
    (F f).map (Functor.Monoidal.εIso (ν Y)).inv

private theorem ε_comp_comparisonPushUnitHom :
    ε (ν X) ≫ (ν X).map (ε (G f)) ≫ comparisonPushUnitHom R f = ε (F f) := by
  have := isMonoidal_comparisonPush R f
  have hu := NatTrans.IsMonoidal.unit (τ := lowerStarComparisonUpperStarBaseChange f A)
  simp only [Functor.LaxMonoidal.comp_ε, Category.assoc] at hu
  simp only [comparisonPushUnitHom]
  rw [reassoc_of% hu, ← (F f).map_comp]
  rw [show ε (ν Y) ≫ (Functor.Monoidal.εIso (ν Y)).inv = 𝟙 _ from
    (Functor.Monoidal.εIso (ν Y)).hom_inv_id, (F f).map_id, Category.comp_id]

private theorem comparisonPushUnitHom_comp (g : Z ⟶ Y) :
    (ν X).map ((Etale.lowerStarComp A g f).hom.app (𝟙_ _)) ≫
        comparisonPushUnitHom R (g ≫ f) =
      (lowerStarComparisonUpperStarBaseChange f A).app ((G g).obj (𝟙_ _)) ≫
        (F f).map (comparisonPushUnitHom R g) ≫
        (ProEtale.lowerStarComp A g f).hom.app (𝟙_ _) := by
  let c := Etale.lowerStarComp A g f
  let d := ProEtale.lowerStarComp A g f
  apply (cancel_epi ((ν X).map (c.inv.app (𝟙_ _)))).1
  rw [← (ν X).map_comp_assoc, Iso.inv_hom_id_app, (ν X).map_id, Category.id_comp]
  simp only [comparisonPushUnitHom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% (lowerStarComparisonUpperStarBaseChange_app_comp A g f (𝟙_ _))]
  have hn := d.hom.naturality (Functor.Monoidal.εIso (ν Z)).inv
  simp only [d, Functor.comp_map] at hn
  rw [hn, Iso.inv_hom_id_app_assoc]

/-- Restriction of étale sections along a map `g` over the base. -/
private abbrev etalePushDeck (g : Y ⟶ Y) (hg : g ≫ f = f) :
    (G f).obj (𝟙_ _) ⟶ (G f).obj (𝟙_ _) :=
  Etale.lowerStarConstantSheafEndOfOver (Λ := R) f g hg

/-- Restriction of pro-étale sections along a map `g` over the base. -/
private def proEtalePushDeck (g : Y ⟶ Y) (hg : g ≫ f = f) :
    (F f).obj (𝟙_ _) ⟶ (F f).obj (𝟙_ _) :=
  (F f).map (ε (F g)) ≫ (ProEtale.lowerStarComp A g f).hom.app (𝟙_ _) ≫
    eqToHom (congrArg (fun t ↦ (F t).obj (𝟙_ _)) hg)

/-- The site comparison commutes with restriction of sections along a map over the base. -/
private theorem map_lowerStarConstantSheafEndOfOver_comp_comparisonPushUnitHom
    (g : Y ⟶ Y) (hg : g ≫ f = f) :
    (ν X).map (Etale.lowerStarConstantSheafEndOfOver (Λ := R) f g hg) ≫
        comparisonPushUnitHom R f =
      comparisonPushUnitHom R f ≫ proEtalePushDeck R f g hg := by
  unfold proEtalePushDeck
  suffices ∀ (Z : Scheme.{u}) (g : Z ⟶ Y) (q : Z ⟶ X) (hq : g ≫ f = q),
      (ν X).map (Etale.lowerStarConstantSheafMapOfOver (Λ := R) f q g hq) ≫
          comparisonPushUnitHom R q =
        comparisonPushUnitHom R f ≫ (F f).map (ε (F g)) ≫
          (ProEtale.lowerStarComp A g f).hom.app (𝟙_ _) ≫
          eqToHom (congrArg (fun t ↦ (F t).obj (𝟙_ _)) hq) by
    rw [Etale.lowerStarConstantSheafEndOfOver_eq_mapOfOver]
    exact this Y g f hg
  intro Z g q hq
  subst q
  simp only [Etale.lowerStarConstantSheafMapOfOver, Functor.map_comp, Category.assoc,
    eqToHom_refl, Category.comp_id]
  rw [comparisonPushUnitHom_comp]
  have hn := (lowerStarComparisonUpperStarBaseChange f A).naturality (ε (G g))
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn]
  simp only [comparisonPushUnitHom, Category.assoc, ← (F f).map_comp_assoc]
  congr 2
  apply congrArg (F f).map
  apply (cancel_epi (ε (ν Y))).1
  have hunit : ε (ν Y) ≫ (Functor.Monoidal.εIso (ν Y)).inv = 𝟙 _ :=
    (Functor.Monoidal.εIso (ν Y)).hom_inv_id
  rw [← Category.assoc (ε (ν Y)) (Functor.Monoidal.εIso (ν Y)).inv, hunit, Category.id_comp]
  exact ε_comp_comparisonPushUnitHom R g

end EtaleComparison

section FiniteCoefficients

variable (T : Type) [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T]

local notation "Λ" => Profinite.continuousMapRingObj T
local notation "Φ" => finiteCoefficientModEquivalence
local notation "A" => ModuleCat (ULift T)

attribute [local instance 20000] AlgebraicGeometry.ProEtale.sheafBraidedCategory
attribute [local instance 30000] CondensedRing.monoidal_upperStar

@[instance_reducible]
private def finiteCoefficientMonoidal (X : Scheme.{u}) : (Φ X T).functor.Monoidal :=
  (canonicalFiniteCoefficientTensor T X).exists.choose

attribute [local instance] finiteCoefficientMonoidal

private theorem finiteCoefficientMonoidal_normalized (X : Scheme.{u}) :
    CanonicalFiniteTensorNormalized T X (finiteCoefficientMonoidal T X) :=
  (canonicalFiniteCoefficientTensor T X).exists.choose_spec

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X)

local notation "F" => ProEtale.lowerStar A
local notation "G" => CondensedRing.lowerStar Λ
local notation "Φf" X:max => Equivalence.functor (Φ X T)

private def condensedPushUnitHom :
    (Φf X).obj ((G f).obj (𝟙_ _)) ⟶ (F f).obj (𝟙_ _) :=
  (lowerStarFiniteCoefficientModEquivalenceIso f T).hom.app (𝟙_ _) ≫
    (F f).map (Functor.Monoidal.εIso (Φf Y)).inv

private def condensedUnitMap :
    (𝟙_ _) ⟶ (G f).obj (𝟙_ _) :=
  (CondensedRing.upperStarLowerStarAdjunction Λ f).unit.app (𝟙_ _) ≫
    (G f).map (Functor.Monoidal.εIso (CondensedRing.upperStar Λ f)).inv

set_option synthInstance.maxSize 2048 in
private theorem ε_comp_condensedPushUnitHom :
    ε (Φf X) ≫ (Φf X).map (condensedUnitMap T f) ≫ condensedPushUnitHom T f = ε (F f) := by
  let a := CondensedRing.upperStarLowerStarAdjunction Λ f
  let a' := ProEtale.upperStarLowerStarAdjunction A f
  let l := upperStarFiniteCoefficientModEquivalenceIso f T
  let r := lowerStarFiniteCoefficientModEquivalenceIso f T
  have : NatTrans.IsMonoidal l.hom :=
    canonicalFiniteCoefficientPullTensor T f (finiteCoefficientMonoidal T Y)
      (finiteCoefficientMonoidal T X) (finiteCoefficientMonoidal_normalized T Y)
      (finiteCoefficientMonoidal_normalized T X)
  let r' := Iso.inverseCompIso (Iso.isoCompInverse r ≪≫ Functor.associator _ _ _)
  have h := (unit_app_comp_map_conjugateIsoEquiv_symm_inv_app a a' (Φ X T) (Φ Y T) r r'
    (fun b ↦ by simp [r']) (𝟙_ _)).symm
  exact (map_unit_comp_pushforwardComparison a a' l r.hom h).trans
    (a'.unit_app_unit_comp_map_η)

private theorem condensedPushUnitHom_comp (g : Z ⟶ Y) :
    (Φf X).map ((CondensedRing.lowerStarComp Λ g f).hom.app (𝟙_ _)) ≫
        condensedPushUnitHom T (g ≫ f) =
      (lowerStarFiniteCoefficientModEquivalenceIso f T).hom.app ((G g).obj (𝟙_ _)) ≫
        (F f).map (condensedPushUnitHom T g) ≫
        (ProEtale.lowerStarComp A g f).hom.app (𝟙_ _) := by
  simp only [condensedPushUnitHom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% (lowerStarFiniteCoefficientModEquivalenceIso_comp T g f (𝟙_ _))]
  have hn := (ProEtale.lowerStarComp A g f).hom.naturality
    (Functor.Monoidal.εIso (Φf Z)).inv
  simp only [Functor.comp_map] at hn
  rw [hn]

private def condensedPushDeck (g : Y ⟶ Y) (hg : g ≫ f = f) :
    (G f).obj (𝟙_ _) ⟶ (G f).obj (𝟙_ _) :=
  (G f).map (condensedUnitMap T g) ≫ (CondensedRing.lowerStarComp Λ g f).hom.app (𝟙_ _) ≫
    eqToHom (congrArg (fun t ↦ (G t).obj (𝟙_ _)) hg)

private theorem map_condensedDirectImageEnd_comp_condensedPushUnitHom
    (g : Y ⟶ Y) (hg : g ≫ f = f) :
    (Φf X).map (condensedPushDeck T f g hg) ≫ condensedPushUnitHom T f =
      condensedPushUnitHom T f ≫ proEtalePushDeck (ULift.{u + 1} T) f g hg := by
  unfold condensedPushDeck proEtalePushDeck
  suffices ∀ (Z : Scheme.{u}) (g : Z ⟶ Y) (q : Z ⟶ X) (hq : g ≫ f = q),
    (Φf X).map ((G f).map (condensedUnitMap T g) ≫
        (CondensedRing.lowerStarComp Λ g f).hom.app (𝟙_ _) ≫
        eqToHom (congrArg (fun t ↦ (G t).obj (𝟙_ _)) hq)) ≫
        condensedPushUnitHom T q =
      condensedPushUnitHom T f ≫ (F f).map (ε (F g)) ≫
        (ProEtale.lowerStarComp A g f).hom.app (𝟙_ _) ≫
        eqToHom (congrArg (fun t ↦ (F t).obj (𝟙_ _)) hq) from this Y g f hg
  intro Z g q hq
  subst q
  simp only [eqToHom_refl, Category.comp_id, Functor.map_comp, Category.assoc]
  rw [condensedPushUnitHom_comp]
  have hn := (lowerStarFiniteCoefficientModEquivalenceIso f T).hom.naturality (condensedUnitMap T g)
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn]
  simp only [condensedPushUnitHom, Category.assoc, ← (F f).map_comp_assoc]
  congr 2
  apply congrArg (F f).map
  apply (cancel_epi (ε (Φf Y))).1
  have hunit : ε (Φf Y) ≫ (Functor.Monoidal.εIso (Φf Y)).inv = 𝟙 _ :=
    (Functor.Monoidal.εIso (Φf Y)).hom_inv_id
  rw [← Category.assoc (ε (Φf Y)) (Functor.Monoidal.εIso (Φf Y)).inv, hunit, Category.id_comp]
  exact ε_comp_condensedPushUnitHom T g

private theorem isIso_condensedPushUnitHom : IsIso (condensedPushUnitHom T f) := by
  unfold condensedPushUnitHom
  infer_instance

omit [TopologicalSpace T] [IsTopologicalRing T] [DiscreteTopology T] [Finite T] in
private theorem isIso_comparisonPushUnitHom [QuasiCompact f] [QuasiSeparated f] :
    IsIso (comparisonPushUnitHom (ULift.{u + 1} T) f) := by
  have := isIso_lowerStarComparisonUpperStarBaseChange f (ModuleCat.{u + 1} (ULift.{u + 1} T))
  unfold comparisonPushUnitHom
  infer_instance

private def finiteCoefficientPushComparison [QuasiCompact f] [QuasiSeparated f] :
    (Φf X).obj ((G f).obj (𝟙_ _)) ≅ (comparisonUpperStar A X).obj ((Etale.lowerStar A f).obj (𝟙_ _)) := by
  letI : IsIso (condensedPushUnitHom T f) := isIso_condensedPushUnitHom T f
  letI : IsIso (comparisonPushUnitHom (ULift.{u + 1} T) f) := isIso_comparisonPushUnitHom T f
  exact asIso (condensedPushUnitHom T f) ≪≫
    (asIso (comparisonPushUnitHom (ULift.{u + 1} T) f)).symm

private theorem finiteCoefficientPushComparison_hom_comp [QuasiCompact f] [QuasiSeparated f] :
    (finiteCoefficientPushComparison T f).hom ≫ comparisonPushUnitHom (ULift.{u + 1} T) f =
      condensedPushUnitHom T f := by
  let : IsIso (condensedPushUnitHom T f) := isIso_condensedPushUnitHom T f
  let : IsIso (comparisonPushUnitHom (ULift.{u + 1} T) f) := isIso_comparisonPushUnitHom T f
  let e := asIso (comparisonPushUnitHom (ULift.{u + 1} T) f)
  change (condensedPushUnitHom T f ≫ e.inv) ≫ e.hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem finiteCoefficientPushComparison_deck [QuasiCompact f] [QuasiSeparated f]
    (g : Y ⟶ Y) (hg : g ≫ f = f)
    (a : (G f).obj (𝟙_ _) ⟶ (G f).obj (𝟙_ _))
    (b : (Etale.lowerStar A f).obj (𝟙_ _) ⟶ (Etale.lowerStar A f).obj (𝟙_ _))
    (ha : condensedPushDeck T f g hg = a)
    (hb : etalePushDeck (ULift.{u + 1} T) f g hg = b) :
    (Φf X).map a ≫ (finiteCoefficientPushComparison T f).hom =
      (finiteCoefficientPushComparison T f).hom ≫ (comparisonUpperStar A X).map b := by
  subst a b
  have := isIso_comparisonPushUnitHom T f
  exact intertwine_of_comp_mono _ _ _ (finiteCoefficientPushComparison_hom_comp T f) _ _
    (proEtalePushDeck (ULift.{u + 1} T) f g hg)
    (map_condensedDirectImageEnd_comp_condensedPushUnitHom T f g hg)
    (map_lowerStarConstantSheafEndOfOver_comp_comparisonPushUnitHom (ULift.{u + 1} T) f g hg)

private theorem map_continuousMapConstRingHom_smul
    {M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (t : ULift.{u + 1} T) (v : M ⟶ N) :
    let := Mod.linearOfRingHom (Γ.mapFunctor (upperStarFromPoint X) (R := Λ))
    (Φf X).map ((Profinite.continuousMapConstRingHom T).comp ULift.ringEquiv.toRingHom t • v) =
      t • (Φf X).map v := by
  intro
  obtain ⟨t⟩ := t
  ext U x
  change ((Profinite.continuousMapConstRingHom.{u} T t • v).hom.hom.app U) x =
    (ULift.up t : ULift.{u + 1} T) • (((Φf X).map v).hom.app U x)
  rw [Mod.linearOfRingHom_smul_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app]
  erw [AddCommGrpCat.comp_apply]
  exact (finiteCoefficientModEquivalence_smul X T N U t (v.hom.hom.app U x)).symm

variable (k : Type u) [Field k] [Fintype k]

local notation "X₁" => AffineSpace PUnit (Spec (CommRingCat.of k))
local notation "π" => AffineSpace.artinSchreierMap PUnit (Spec (CommRingCat.of k)) (Fintype.card k)
local notation "ν" => comparisonUpperStar A

set_option allowUnsafeReducibility true in
attribute [local reducible] condensedArtinSchreierPushforward

omit [DiscreteTopology T] [Finite T] in
set_option maxHeartbeats 300000 in
private theorem translationOnPushUnit_eq (c : k) :
    condensedPushDeck T π (Etale.artinSchreierTranslation k c)
        (Etale.artinSchreierTranslation_comp_artinSchreierMap k c) =
      (condensedArtinSchreierTranslationAction Λ k c).asHom := by
  unfold condensedArtinSchreierTranslationAction condensedPushDeck condensedUnitMap
  simp only [Adjunction.homEquiv_unit]
  rfl

/-- The direct-image comparison, with the source written as the condensed Artin–Schreier
pushforward. The two descriptions of that object agree definitionally; the identification is
made by an `eqToIso` before applying the finite-coefficient equivalence. -/
private def artinSchreierPushComparison :
    (Φf X₁).obj (condensedArtinSchreierPushforward Λ k) ≅
      (ν X₁).obj ((Etale.lowerStar A π).obj (𝟙_ _)) :=
  isoOfEqObj (Φf X₁) (finiteCoefficientPushComparison T π) rfl

omit [TopologicalSpace T] [IsTopologicalRing T] [DiscreteTopology T] [Finite T] in
private theorem etalePushDeck_translation (c : k) :
    etalePushDeck (ULift.{u + 1} T) π (Etale.artinSchreierTranslation k c)
        (Etale.artinSchreierTranslation_comp_artinSchreierMap k c) =
      Etale.artinSchreierTranslationAction (ULift.{u + 1} T) k c :=
  rfl

private theorem pushComparison_deck_translation (c : k) :
    (Φf X₁).map (condensedPushDeck T π (Etale.artinSchreierTranslation k c)
        (Etale.artinSchreierTranslation_comp_artinSchreierMap k c)) ≫
      (finiteCoefficientPushComparison T π).hom =
    (finiteCoefficientPushComparison T π).hom ≫
      (ν X₁).map (etalePushDeck (ULift.{u + 1} T) π (Etale.artinSchreierTranslation k c)
        (Etale.artinSchreierTranslation_comp_artinSchreierMap k c)) :=
  finiteCoefficientPushComparison_deck T π _ _ _ _ rfl rfl

private theorem pushComparison_translation (c : k) :
    (Φf X₁).map (condensedPushDeck T π (Etale.artinSchreierTranslation k c)
        (Etale.artinSchreierTranslation_comp_artinSchreierMap k c)) ≫
      (finiteCoefficientPushComparison T π).hom =
    (finiteCoefficientPushComparison T π).hom ≫
      (ν X₁).map (Etale.artinSchreierTranslationAction (ULift.{u + 1} T) k c) := by
  rw [← etalePushDeck_translation T k c]
  exact pushComparison_deck_translation T k c

private theorem artinSchreierPushComparison_translation (c : k) :
    (Φf X₁).map (condensedArtinSchreierTranslationAction Λ k c).asHom ≫
        (artinSchreierPushComparison T k).hom =
      (artinSchreierPushComparison T k).hom ≫
        (ν X₁).map (Etale.artinSchreierTranslationAction (ULift.{u + 1} T) k c) :=
  isoOfEqObj_conj (Φf X₁) (finiteCoefficientPushComparison T π)
    (X := condensedArtinSchreierPushforward Λ k) rfl _ _ _
    (comp_eqToHom_of_heq _ _ _ (heq_of_eq (translationOnPushUnit_eq T k c)).symm)
    (pushComparison_translation T k c)

local notation "ψc" ψ:max => (Profinite.continuousMapConstRingHom T).toMonoidHom.compAddChar ψ
set_option hygiene false in
local notation "ψe" ψ:max =>
  (ULift.ringEquiv.symm.toMonoidHom.compAddChar ψ : AddChar k (ULift.{u + 1} T))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 3000 in
private theorem artinSchreierPushComparison_projector
    [Invertible (Fintype.card k : ULift.{u + 1} T)] (ψ : AddChar k T)
    (e : (Φf X₁).obj (condensedArtinSchreierPushforward Λ k) ≅
      (ν X₁).obj ((Etale.lowerStar A π).obj (𝟙_ _)))
    (he : ∀ c : k, (Φf X₁).map (condensedArtinSchreierTranslationAction Λ k c).asHom ≫ e.hom =
      e.hom ≫ (ν X₁).map (Etale.artinSchreierTranslationAction (ULift.{u + 1} T) k c)) :
    (Φf X₁).map (condensedArtinSchreierProjector Λ k (ψc ψ)).asHom ≫ e.hom =
      e.hom ≫ (ν X₁).map (Etale.artinSchreierIdempotent (ψe ψ)) := by
  classical
  let p := Profinite.continuousMapConstRingHom.{u} T
  let r : ULift.{u + 1} T →+* Γ Λ := p.comp ULift.ringEquiv.toRingHom
  have hq : IsUnit (Fintype.card k : Γ Λ) := by
    simpa only [map_natCast] using (isUnit_of_invertible (Fintype.card k : ULift.{u + 1} T)).map r
  let := hq.invertible
  let := Mod.linearOfRingHom (Γ.mapFunctor (upperStarFromPoint X₁) (R := Λ))
  let w (a : k) := ⅟(Fintype.card k : ULift.{u + 1} T) * (ψe ψ) (-a)
  have hr : r (⅟(Fintype.card k : ULift.{u + 1} T)) = ⅟(Fintype.card k : Γ Λ) := by
    have hr' := map_natCast r (Fintype.card k)
    let : Invertible (r (Fintype.card k : ULift.{u + 1} T)) := Invertible.map r _
    simpa only [hr'] using map_invOf r (Fintype.card k : ULift.{u + 1} T)
  have hs (c : k) : r (w c) = ⅟(Fintype.card k : Γ Λ) * (ψc ψ) (-c) := by
    dsimp only [w]
    rw [map_mul, hr]
    rfl
  refine intertwine_weighted_sums (Φf X₁) (ν X₁) e Finset.univ r w
    (fun c ↦ (condensedArtinSchreierTranslationAction Λ k c).asHom)
    (Etale.artinSchreierTranslationAction (ULift.{u + 1} T) k)
    (map_continuousMapConstRingHom_smul T) he _ _ ?_ rfl
  simp only [condensedArtinSchreierProjector_eq_sum, End.sum_asHom, End.smul_asHom, hs]

/-- The finite-coefficient equivalence carries the condensed Artin–Schreier sheaf to
the pro-étale pullback of the étale Artin–Schreier sheaf of the same character. -/
theorem nonempty_iso_finiteCoefficient_artinSchreier
    [Invertible (Fintype.card k : ULift.{u + 1} T)] (ψ : AddChar k T) :
    Nonempty ((Φf X₁).obj (condensedArtinSchreierSheaf Λ k (ψc ψ)) ≅
      (ν X₁).obj (Etale.artinSchreierSheaf (ψe ψ))) :=
  ⟨isoOfEqObjs (Φf X₁) (ν X₁)
    (iso_preserved_images (Φf X₁) (ν X₁) _ _ (artinSchreierPushComparison T k)
      (artinSchreierPushComparison_projector T k ψ (artinSchreierPushComparison T k)
        (artinSchreierPushComparison_translation T k))) rfl rfl⟩

private theorem nonempty_finiteCoefficientEtaleOriginOfPullback {V W : Scheme.{u}} (g : W ⟶ V)
    {M : Mod (Sheaf (Scheme.ProEt.topology V) Ab.{u + 1}) (condensedRingObj Λ V)}
    {N : Sheaf V.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} T))}
    (h : Nonempty ((Φf V).obj M ≅ (ν V).obj N))
    {M' : Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) (condensedRingObj Λ W)}
    {N' : Sheaf W.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} T))}
    (hM : M' = (CondensedRing.upperStar Λ g).obj M) (hN : N' = (Etale.upperStar A g).obj N) :
    Nonempty ((Φf W).obj M' ≅ (ν W).obj N') := by
  obtain ⟨e⟩ := h
  let e' : (Φf W).obj ((CondensedRing.upperStar Λ g).obj M) ≅
      (ν W).obj ((Etale.upperStar A g).obj N) :=
    (upperStarFiniteCoefficientModEquivalenceIso g T).app M ≪≫
      (ProEtale.upperStar A g).mapIso e ≪≫ (comparisonUpperStarCompUpperStarIso A g).app N
  exact ⟨isoOfEqObjs (Φf W) (ν W) e' hM hN⟩

variable {W : Scheme.{u}} [W.Over (Spec (.of k))]

/-- The finite-coefficient comparison of the Artin–Schreier sheaf of a global function. -/
theorem nonempty_iso_finiteCoefficient_artinSchreierSheafOf
    [Invertible (Fintype.card k : ULift.{u + 1} T)] (ψ : AddChar k T) (b : Γ(W, ⊤)) :
    Nonempty ((Φf W).obj (condensedArtinSchreierSheafOf Λ k W (ψc ψ) b) ≅
      (ν W).obj (Etale.artinSchreierSheafOf W (ψe ψ) b)) :=
  nonempty_finiteCoefficientEtaleOriginOfPullback T
    (AffineSpace.homOfVector (W ↘ Spec (.of k)) fun _ ↦ b)
    (nonempty_iso_finiteCoefficient_artinSchreier T k ψ) rfl rfl

end FiniteCoefficients

end Langlands.ProEtale
