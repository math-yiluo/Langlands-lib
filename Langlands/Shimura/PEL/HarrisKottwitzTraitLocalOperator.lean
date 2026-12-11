import Batteries.Tactic.OpenPrivate
import Langlands.Geometry.EtaleFrobeniusModelCorrespondence
import Langlands.Shimura.Coefficients.EtaleVaryingPointTransport
import Langlands.Shimura.PEL.HarrisKottwitzFixedPointSections
import Langlands.Shimura.PEL.HarrisKottwitzPointCount

/-! # The étale local operator of the Harris trait correspondence -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private modelPointSectionsIso_hom_app from Langlands.Geometry.EtaleModelPointSections
open private modelPointSectionsIso_inv_app_comp from Langlands.Geometry.EtaleFrobeniusBetweenPoints
open private inverseImagePair_refl inverseImagePair_assoc_app
  from Langlands.Geometry.EtaleInverseImageSquareLaws
open private modelFrobeniusPower_eq_iterate
  from Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open private residueSpectrum_char residueIterate_comp_geometricFrobenius
  from Langlands.Shimura.PEL.HarrisKottwitzFixedPointSections
open private residueSpectrum_geometricFrobenius_comp_iterate
  from Langlands.Shimura.PEL.HarrisKottwitzSpecialFrobenius

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Functor Opposite
open Langlands.Geometry Langlands.Shimura.Coefficients
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz
open NumberField IsLocalRing
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

section Comparisons

variable {R : Type u} [CommRing R] {X X' C C' Z : Scheme.{u}}

local notation "I[" f "]" => inverseImage f R
local notation "Q" => sections Z R

private theorem pointSectionsPullbackAlong_modelPointSectionsIso_app
    (L : ℕᵒᵖ ⥤ ModuleSheaf X R) (pr : X' ⟶ X)
    {x y : Z ⟶ X'} {p q : Z ⟶ X}
    (hx : x ≫ pr = p) (hy : y ≫ pr = q)
    (g : Z ⟶ Z) (hg : g ≫ x = y) (hg' : g ≫ p = q) (i : ℕᵒᵖ) :
    (pointSectionsPullbackAlong (L ⋙ I[pr]) x y g hg).app i ≫
        (modelPointSectionsIso L pr y hy).hom.app i =
      (modelPointSectionsIso L pr x hx).hom.app i ≫
        (pointSectionsPullbackAlong L p q g hg').app i := by
  simp only [pointSectionsPullbackAlong_app, modelPointSectionsIso_hom_app,
    sectionsPullbackWithCoefficients, Functor.comp_obj]
  let G := L.obj i
  let α := (projectionInverseImageIso R pr p x hx).hom.app G
  have hn := (sectionsPullback g R).naturality α
  change (Q).map α ≫ (sectionsPullback g R).app (I[p].obj G) =
    (sectionsPullback g R).app (I[x].obj (I[pr].obj G)) ≫ (Q).map (I[g].map α) at hn
  rw [Category.assoc, reassoc_of% hn, ← (Q).map_comp, ← (Q).map_comp,
    projectionInverseImageIso_paste R pr p q x g y hx hg' hy hg G]

variable {pr : X' ⟶ X} {prC : C' ⟶ C}
variable {a b : C ⟶ X} {a' b' : C' ⟶ X'}
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X R}

private theorem inverseImageSquare_point
    (ha : a' ≫ pr = prC ≫ a) (z : Z ⟶ C')
    (hza : (z ≫ a') ≫ pr = (z ≫ prC) ≫ a) (G : ModuleSheaf X R) :
    I[z].map ((inverseImageSquare R pr a a' prC ha).hom.app G) ≫
      (inverseImageComp R prC z).hom.app (I[a].obj G) ≫
        (inverseImageComp R a (z ≫ prC)).hom.app G =
      (inverseImageComp R a' z).hom.app (I[pr].obj G) ≫
        (projectionInverseImageIso R pr ((z ≫ prC) ≫ a) (z ≫ a') hza).hom.app G := by
  have he := (Category.assoc z prC a).symm
  have ha₁ := inverseImagePair_assoc_app R pr a' z ha rfl he hza G
  have ha₂ := inverseImagePair_assoc_app R a prC z rfl rfl he rfl G
  simp only [inverseImagePair_refl] at ha₁ ha₂
  rw [← ha₂, ← I[z].map_comp_assoc]
  simp only [inverseImageSquare, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact ha₁

private theorem correspondencePointSectionsMap_baseChange
    (ha : a' ≫ pr = prC ≫ a) (hb : b' ≫ pr = prC ≫ b)
    (u : L ⋙ I[b] ⟶ L ⋙ I[a]) (z : Z ⟶ C')
    (hza : (z ≫ a') ≫ pr = (z ≫ prC) ≫ a)
    (hzb : (z ≫ b') ≫ pr = (z ≫ prC) ≫ b) :
    correspondencePointSectionsMap (R := R) (correspondenceCoefficient (𝒪 := R) ha hb u) z ≫
        (modelPointSectionsIso L pr (z ≫ a') hza).hom =
      (modelPointSectionsIso L pr (z ≫ b') hzb).hom ≫
        correspondencePointSectionsMap (R := R) u (z ≫ prC) := by
  refine NatTrans.ext (funext fun i => ?_)
  let G := L.obj i
  let γa := (inverseImageSquare R pr a a' prC ha).app G
  let γb := (inverseImageSquare R pr b b' prC hb).app G
  let ea := (projectionInverseImageIso R pr ((z ≫ prC) ≫ a) (z ≫ a') hza).app G
  let eb := (projectionInverseImageIso R pr ((z ≫ prC) ≫ b) (z ≫ b') hzb).app G
  let κa := (inverseImageComp R a' z).app (I[pr].obj G)
  let κb := (inverseImageComp R b' z).app (I[pr].obj G)
  let ηa := (inverseImageComp R a (z ≫ prC)).app G
  let ηb := (inverseImageComp R b (z ≫ prC)).app G
  let e := (inverseImageComp R prC z).hom
  have hA : I[z].map γa.inv ≫ κa.hom ≫ ea.hom = e.app (I[a].obj G) ≫ ηa.hom := by
    rw [show κa.hom ≫ ea.hom = _ from (inverseImageSquare_point (R := R) ha z hza G).symm,
      ← I[z].map_comp_assoc]
    change I[z].map (γa.inv ≫ γa.hom) ≫ e.app (I[a].obj G) ≫ ηa.hom = _
    rw [γa.inv_hom_id, I[z].map_id, Category.id_comp]
  have hB : κb.inv ≫ I[z].map γb.hom ≫ e.app (I[b].obj G) = eb.hom ≫ ηb.inv := by
    have h := inverseImageSquare_point (R := R) hb z hzb G
    change I[z].map γb.hom ≫ e.app (I[b].obj G) ≫ ηb.hom = κb.hom ≫ eb.hom at h
    have hh := congrArg (fun t => t ≫ ηb.inv) h
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hh
    rw [hh, κb.inv_hom_id_assoc]
  let f : I[b].obj G ⟶ I[a].obj G := u.app i
  have hn : I[z].map (I[prC].map f) ≫ e.app (I[a].obj G) =
      e.app (I[b].obj G) ≫ I[z ≫ prC].map f := e.naturality f
  simp only [correspondencePointSectionsMap, correspondenceCoefficient, NatTrans.comp_app,
    modelPointSectionsIso_hom_app, modelPointSectionsIso_inv_app_comp, whiskerLeft_app,
    whiskerRight_app, Functor.comp_obj]
  simp only [← (Q).map_comp, Category.assoc]
  apply congrArg (Q).map
  change κb.inv ≫ I[z].map (γb.hom ≫ I[prC].map f ≫ γa.inv) ≫
    (projectionInverseImageIso R a' (z ≫ a') z rfl).hom.app (I[pr].obj G) ≫ ea.hom =
    eb.hom ≫ ηb.inv ≫ I[z ≫ prC].map f ≫
      (projectionInverseImageIso R a ((z ≫ prC) ≫ a) (z ≫ prC) rfl).hom.app G
  simp only [inverseImagePair_refl, I[z].map_comp, Category.assoc]
  rw [show (inverseImageComp R a' z).hom.app (I[pr].obj G) = κa.hom by rfl, hA,
    reassoc_of% hn, ← reassoc_of% hB]
  rfl

end Comparisons

section Trait

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove F (rationalPrimePlace p))
  {X C : Over (Spec (.of (CMIntegralTraitRing v.1)))} (a b : C ⟶ X)
  {R : Type} [CommRing R] {L : ℕᵒᵖ ⥤ ModuleSheaf X.left R}

local notation "κ" => LocalResidueClosure v.1
local notation "k" => ResidueField (CMIntegralTraitRing v.1)
local notation "Z" => Spec (.of κ)
local notation "I[" f "]" => inverseImage f R
local notation "Xs" S:max => placeGeometricSpecialFibre v.1 (Over.hom S)
local notation "pr" S:max => placeGeometricSpecialToClosedFibre v.1 (Over.hom S)
local notation "c" S:max => pullback.fst (Over.hom S) (cmIntegralTraitClosedMap v.1)
local notation "g" j:max => localResidueSpectrumMap v.1 (geometricFrobeniusLift v.1 ^ j)
local notation "geomFrob" j:max => placeGeometricSpecialFrobenius v.1 X.hom j
local notation "φ" j:max => End.asHom (End.of (placeClosedFibreStructure v.1 X.hom).modelFrobenius ^ j)

/-- The geometric fixed points used in `traitFixedPointSum`. -/
abbrev traitCorrespondenceFixedPoints (j : ℕ) :=
  fixedPoints (placeGeometricSpecialToResidueClosure v.1 X.hom) (geometricLevelMap v a)
    (geometricLevelMap v b) (geomFrob j)

/-- Project a geometric point to the original trait model of the correspondence. -/
def traitCorrespondencePoint (y : Z ⟶ Xs C) : Z ⟶ C.left :=
  (y ≫ pr C) ≫ c C

theorem traitCorrespondencePoint_eq_projection (y : Z ⟶ Xs C) :
    traitCorrespondencePoint v y = y ≫ placeGeometricSpecialProjection v.1 C.hom := by
  rw [traitCorrespondencePoint, Category.assoc]
  exact congrArg (fun t => y ≫ t) (placeGeometricSpecialToClosedFibre_fst v.1 C.hom)

/-- Project a geometric point to the trait model and compose with its leg. -/
abbrev traitLegPoint (y : Z ⟶ Xs C) : Z ⟶ X.left :=
  traitCorrespondencePoint v y ≫ a.left

private theorem traitLegPoint_eq (y : Z ⟶ Xs C) :
    ((y ≫ pr C) ≫ closedLevelMap v a) ≫ c X = traitLegPoint v a y := by
  simp only [traitLegPoint, traitCorrespondencePoint, Category.assoc, closedLevelMap_fst]

private theorem inverseFrobenius_legPoint_closed (j : ℕ)
    (y : traitCorrespondenceFixedPoints v a b j) :
    g j ≫ ((y.1 ≫ pr C) ≫ closedLevelMap v a) = (y.1 ≫ pr C) ≫ closedLevelMap v b := by
  let x := (y.1 ≫ pr C) ≫ closedLevelMap v a
  let z := (y.1 ≫ pr C) ≫ closedLevelMap v b
  let f₀ := placeClosedFibreStructure v.1 X.hom
  have h : x = z ≫ φ j := by
    change (y.1 ≫ pr C) ≫ closedLevelMap v a = ((y.1 ≫ pr C) ≫ closedLevelMap v b) ≫ φ j
    have h := congrArg (fun t => t ≫ pr X) y.2.2
    simp only [Category.assoc, geometricLevelMap_closed v a,
      reassoc_of% (geometricLevelMap_closed v b), placeGeometricSpecialFrobenius_closed] at h ⊢
    exact h
  change g j ≫ x = z
  rw [h, modelFrobeniusPower_eq_iterate f₀ j]
  exact calc
    _ = g j ≫ (Z).iterateFrobenius (FiniteField.ringChar_prime k) (residueSpectrum_char v.1)
        (FiniteField.frobeniusExponent k * j) ≫ z := by
      rw [Scheme.comp_iterateFrobenius _ _ _ (residueSpectrum_char v.1)]
    _ = z := by
      have hInv : g j ≫ (Z).iterateFrobenius (FiniteField.ringChar_prime k)
          (residueSpectrum_char v.1) (FiniteField.frobeniusExponent k * j) = 𝟙 Z :=
        residueSpectrum_geometricFrobenius_comp_iterate v.1 j
      rw [← Category.assoc, hInv, Category.id_comp]

/-- Geometric Frobenius on the residue closure carries the first-leg trait
point to the second-leg trait point by precomposition. -/
theorem inverseFrobenius_traitLegPoint (j : ℕ) (y : traitCorrespondenceFixedPoints v a b j) :
    g j ≫ traitLegPoint v a y.1 = traitLegPoint v b y.1 := by
  rw [← traitLegPoint_eq, ← traitLegPoint_eq, ← Category.assoc,
    inverseFrobenius_legPoint_closed]

local notation "L₀" => L ⋙ I[c X]
local notation "a₀" => closedLevelMap v a
local notation "b₀" => closedLevelMap v b
/-- The summand operator of `traitFixedPointSum`, before taking the λ-adic trace. -/
def traitFixedPointOperator (u : L ⋙ I[b.left] ⟶ L ⋙ I[a.left]) (j : ℕ)
    (y : traitCorrespondenceFixedPoints v a b j) :
    ((((L₀ ⋙ I[pr X]) ⋙ I[geometricLevelMap v a]) ⋙ I[y.1]) ⋙ sections Z R) ⟶
      ((((L₀ ⋙ I[pr X]) ⋙ I[geometricLevelMap v a]) ⋙ I[y.1]) ⋙ sections Z R) := by
  let ψ : (L₀ ⋙ I[pr X]) ⋙ I[geomFrob j] ⟶ L₀ ⋙ I[pr X] :=
    (Functor.associator L₀ I[pr X] I[geomFrob j]).hom ≫ whiskerLeft L₀
      (frobeniusCoefficient (𝒪 := R) (placeClosedFibreStructure v.1 X.hom) (pr X) (geomFrob j) j
        (placeGeometricSpecialFrobenius_closed v.1 X.hom j))
  let t : (L₀ ⋙ I[pr X]) ⋙ I[geometricLevelMap v b] ⟶ (L₀ ⋙ I[pr X]) ⋙ I[geometricLevelMap v a] :=
    correspondenceCoefficient (𝒪 := R) (L := L₀)
      (geometricLevelMap_closed v a) (geometricLevelMap_closed v b)
      (correspondenceCoefficient (closedLevelMap_fst v a) (closedLevelMap_fst v b) u)
  exact localOperator ψ t y.1 y.2.2

/-- Express the local coefficient sections on the geometric first leg as
sections of the original coefficient diagram at the projected trait point. -/
def traitFixedPointSectionsIso (L : ℕᵒᵖ ⥤ ModuleSheaf X.left R) (j : ℕ)
    (y : traitCorrespondenceFixedPoints v a b j) :=
  geometricCorrespondencePointSectionsIso (L ⋙ I[c X]) (geometricLevelMap_closed v a) y.1 ≪≫
    modelPointSectionsIso L (c X) ((y.1 ≫ pr C) ≫ a₀) (traitLegPoint_eq v a y.1)

/-- On the original trait coefficients, the fixed-point operator pulls back
sections from the first-leg point along geometric Frobenius and then applies
the coefficient map of the unmodified correspondence. -/
theorem traitFixedPointOperator_intertwines (u : L ⋙ I[b.left] ⟶ L ⋙ I[a.left]) (j : ℕ)
    (y : traitCorrespondenceFixedPoints v a b j) :
    traitFixedPointOperator v a b u j y ≫ (traitFixedPointSectionsIso v a b L j y).hom =
      (traitFixedPointSectionsIso v a b L j y).hom ≫
        pointSectionsPullbackAlong L (traitLegPoint v a y.1) (traitLegPoint v b y.1)
          (g j) (inverseFrobenius_traitLegPoint v a b j y) ≫
        correspondencePointSectionsMap (R := R) u (traitCorrespondencePoint v y.1) := by
  let z := y.1 ≫ pr C
  let x := z ≫ a₀
  let w := z ≫ b₀
  let e := geometricCorrespondencePointSectionsIso L₀ (geometricLevelMap_closed v a) y.1
  let e₁ := modelPointSectionsIso L (c X) x (traitLegPoint_eq v a y.1)
  let e₂ := modelPointSectionsIso L (c X) w (traitLegPoint_eq v b y.1)
  let hg := inverseFrobenius_legPoint_closed v a b j y
  let hg' := inverseFrobenius_traitLegPoint v a b j y
  let d := traitCorrespondencePoint v y.1
  let u₀ := correspondenceCoefficient (closedLevelMap_fst v a) (closedLevelMap_fst v b) u
  let pullClosed := pointSectionsPullbackAlong L₀ x w (g j) hg
  let pullTrait := pointSectionsPullbackAlong L _ _ (g j) hg'
  let mapClosed := correspondencePointSectionsMap u₀ z
  let mapTrait := correspondencePointSectionsMap u d
  have h₀ : traitFixedPointOperator v a b u j y ≫ e.hom =
      e.hom ≫ pullClosed ≫ mapClosed := by
    refine NatTrans.ext (funext fun i => ?_)
    simp only [pullClosed, NatTrans.comp_app, pointSectionsPullbackAlong_app]
    exact localOperator_frobeniusCoefficient_eq_inversePullback_app
      (placeClosedFibreStructure v.1 X.hom) j (placeGeometricSpecialFrobenius_closed v.1 X.hom j)
      L₀ u₀ (geometricLevelMap_closed v a) (geometricLevelMap_closed v b)
      y.1 y.2.2 (residueSpectrum_char v.1) (g j) hg
      (residueIterate_comp_geometricFrobenius v.1 j) i
  have h₁ : pullClosed ≫ e₂.hom = e₁.hom ≫ pullTrait := by
    refine NatTrans.ext (funext fun i => ?_)
    simp only [NatTrans.comp_app]
    exact pointSectionsPullbackAlong_modelPointSectionsIso_app L (c X)
      (traitLegPoint_eq v a y.1) (traitLegPoint_eq v b y.1) (g j) hg hg' i
  have h₂ : mapClosed ≫ e₁.hom = e₂.hom ≫ mapTrait :=
    correspondencePointSectionsMap_baseChange (closedLevelMap_fst v a) (closedLevelMap_fst v b)
      u z (traitLegPoint_eq v a y.1) (traitLegPoint_eq v b y.1)
  change traitFixedPointOperator v a b u j y ≫ (e.hom ≫ e₁.hom) =
    (e.hom ≫ e₁.hom) ≫ pullTrait ≫ mapTrait
  calc
    _ = (traitFixedPointOperator v a b u j y ≫ e.hom) ≫ e₁.hom := (Category.assoc _ _ _).symm
    _ = (e.hom ≫ pullClosed ≫ mapClosed) ≫ e₁.hom := congrArg (· ≫ e₁.hom) h₀
    _ = e.hom ≫ pullClosed ≫ (mapClosed ≫ e₁.hom) := by simp only [Category.assoc]
    _ = e.hom ≫ pullClosed ≫ (e₂.hom ≫ mapTrait) := congrArg (e.hom ≫ pullClosed ≫ ·) h₂
    _ = e.hom ≫ (pullClosed ≫ e₂.hom) ≫ mapTrait := by simp only [Category.assoc]
    _ = e.hom ≫ (e₁.hom ≫ pullTrait) ≫ mapTrait := congrArg (fun t => e.hom ≫ t ≫ mapTrait) h₁
    _ = _ := by simp only [Category.assoc]

variable (u : L ⋙ I[b.left] ⟶ L ⋙ I[a.left]) (j : ℕ)

/-- Expand the trait trace as the sum of traces of the summand operators. -/
theorem traitFixedPointSum_eq_finsum (Klam : Type) [Field Klam] [Algebra R Klam] :
    traitFixedPointSum v a b Klam u j =
      ∑ᶠ y : traitCorrespondenceFixedPoints v a b j,
        lambdaTrace Klam (traitFixedPointOperator v a b u j y) := rfl

end Trait

end Langlands.Shimura.PEL.KottwitzPointCount
