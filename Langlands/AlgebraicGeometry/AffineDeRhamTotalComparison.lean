import Langlands.AlgebraicGeometry.AffineDeRhamBicomplex
import Langlands.Cohomology.ModuleComplex.NatCochainShortCoordinates
import Langlands.Cohomology.ModuleComplex.TotalCochainCoordinates
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Comparing the homogeneous total complex with explicit cochains -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Langlands.Cohomology.ModuleComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option maxRecDepth 1024

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) (U : Scheme.AffineOpenCover.{u} X)

local notation "up" => ComplexShape.up ℕ

/-- The concrete form presheaves through degree three. -/
def ordinaryDeRhamForms : ℕ → (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R
  | 0 => functions f
  | 1 => oneForms f
  | 2 => twoForms f
  | 3 => threeForms f
  | n + 4 => exteriorForms f (n + 4)

/-- The homogeneous term identifies with the concrete form presheaf. -/
def exteriorOrdinaryIso : (n : ℕ) → exteriorForms f n ≅ ordinaryDeRhamForms f n
  | 0 => exteriorFormsZeroIso f
  | 1 => exteriorFormsOneIso f
  | 2 => exteriorFormsTwoIso f
  | 3 => exteriorFormsThreeIso f
  | _ + 4 => Iso.refl _

private def ordinaryExteriorDifferential (n : ℕ) :
    ordinaryDeRhamForms f n ⟶ ordinaryDeRhamForms f (n + 1) :=
  (exteriorOrdinaryIso f n).inv ≫ (exteriorPresheafComplex f).d n (n + 1) ≫
    (exteriorOrdinaryIso f (n + 1)).hom

/-- The concrete presheaves with their exterior differential in low degrees. -/
def ordinaryDeRhamPresheafComplex : CochainComplex ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) ℕ :=
  CochainComplex.of (ordinaryDeRhamForms f) (ordinaryExteriorDifferential f) fun n => by
    simp only [ordinaryExteriorDifferential, Category.assoc, Iso.hom_inv_id_assoc,
      HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]

private lemma ordinaryDeRhamPresheafComplex_d (n : ℕ) :
    (ordinaryDeRhamPresheafComplex f).d n (n + 1) = ordinaryExteriorDifferential f n :=
  CochainComplex.of_d _ _ _

/-- The comparison respects the differentials of the presheaf complexes. -/
def exteriorOrdinaryComplexIso :
    exteriorPresheafComplex f ≅ ordinaryDeRhamPresheafComplex f :=
  HomologicalComplex.Hom.isoOfComponents (exteriorOrdinaryIso f) (by
    rintro n _ rfl
    rw [ordinaryDeRhamPresheafComplex_d, ordinaryExteriorDifferential, Iso.hom_inv_id_assoc])

private lemma ordinaryExteriorDifferential_zero :
    ordinaryExteriorDifferential f 0 = exteriorD0 f := by
  rw [ordinaryExteriorDifferential, exteriorPresheafComplex_d f 0 (by decide)]
  change (exteriorFormsZeroIso f).inv ≫
    exteriorDifferential f 0 (by decide) ≫ (exteriorFormsOneIso f).hom = _
  rw [exteriorDifferential_zero, Iso.inv_hom_id_assoc]

private lemma ordinaryExteriorDifferential_one :
    ordinaryExteriorDifferential f 1 = exteriorD1 f := by
  rw [ordinaryExteriorDifferential, exteriorPresheafComplex_d f 1 (by decide)]
  change (exteriorFormsOneIso f).inv ≫
    exteriorDifferential f 1 (by decide) ≫ (exteriorFormsTwoIso f).hom = _
  rw [exteriorDifferential_one, Iso.inv_hom_id_assoc]

private lemma ordinaryExteriorDifferential_two :
    ordinaryExteriorDifferential f 2 = exteriorD2 f := by
  rw [ordinaryExteriorDifferential, exteriorPresheafComplex_d f 2 (by decide)]
  change (exteriorFormsTwoIso f).inv ≫
    exteriorDifferential f 2 (by decide) ≫ (exteriorFormsThreeIso f).hom = _
  rw [exteriorDifferential_two, Iso.inv_hom_id_assoc]

/-- The bicomplex of the concrete form presheaves on the chart opens. -/
def ordinaryDeRhamBicomplex : HomologicalComplex₂ (ModuleCat.{u} R) up up :=
  HomologicalComplex₂.flip (((moduleCechComplex U).mapHomologicalComplex up).obj
    (ordinaryDeRhamPresheafComplex f))

/-- The homogeneous and concrete Čech–de Rham total complexes agree. -/
def exteriorOrdinaryTotalIso :
    exteriorCechTotal f U ≅ (ordinaryDeRhamBicomplex f U).total up :=
  (HomologicalComplex₂.totalFunctor _ _ _ up).mapIso
    ((HomologicalComplex₂.flipFunctor _ up up).mapIso
      (((moduleCechComplex U).mapHomologicalComplex up).mapIso (exteriorOrdinaryComplexIso f)))

@[reassoc]
lemma ιTotal_exteriorOrdinaryTotalIso (p q n : ℕ) (h : p + q = n) :
    (exteriorCechBicomplex f U).ιTotal up p q n h ≫ (exteriorOrdinaryTotalIso f U).hom.f n =
      ModuleCat.ofHom (cochainMap U (exteriorOrdinaryIso f q).hom p) ≫
        (ordinaryDeRhamBicomplex f U).ιTotal up p q n h := by
  let ψ : exteriorCechBicomplex f U ⟶ ordinaryDeRhamBicomplex f U :=
    (HomologicalComplex₂.flipFunctor _ up up).map
      (((moduleCechComplex U).mapHomologicalComplex up).map (exteriorOrdinaryComplexIso f).hom)
  exact HomologicalComplex₂.ιTotal_map _ _ ψ up p q n h

lemma ordinaryDeRhamBicomplex_cechD (p n : ℕ) :
    ((ordinaryDeRhamBicomplex f U).d p (p + 1)).f n =
      ModuleCat.ofHom (cechD U (ordinaryDeRhamForms f n) p) :=
  moduleCechComplex_d U (ordinaryDeRhamForms f n) p

private lemma ordinaryDeRhamBicomplex_exterior (p n : ℕ) :
    ((ordinaryDeRhamBicomplex f U).X p).d n (n + 1) =
      ModuleCat.ofHom (cochainMap U (ordinaryExteriorDifferential f n) p) := by
  change ((moduleCechComplex U).map ((ordinaryDeRhamPresheafComplex f).d n (n + 1))).f p = _
  rw [ordinaryDeRhamPresheafComplex_d, moduleCechComplex_map_f]

lemma ordinaryDeRhamBicomplex_exterior_zero (p : ℕ) :
    ((ordinaryDeRhamBicomplex f U).X p).d 0 1 = ModuleCat.ofHom (cochainMap U (exteriorD0 f) p) := by
  rw [ordinaryDeRhamBicomplex_exterior, ordinaryExteriorDifferential_zero]

lemma ordinaryDeRhamBicomplex_exterior_one (p : ℕ) :
    ((ordinaryDeRhamBicomplex f U).X p).d 1 2 = ModuleCat.ofHom (cochainMap U (exteriorD1 f) p) := by
  rw [ordinaryDeRhamBicomplex_exterior, ordinaryExteriorDifferential_one]

lemma ordinaryDeRhamBicomplex_exterior_two (p : ℕ) :
    ((ordinaryDeRhamBicomplex f U).X p).d 2 3 = ModuleCat.ofHom (cochainMap U (exteriorD2 f) p) := by
  rw [ordinaryDeRhamBicomplex_exterior, ordinaryExteriorDifferential_two]

private abbrev ordinaryCochainFamily (n : ℕ) (pq : TotalCochainIndex n) :=
  Cochains U (ordinaryDeRhamForms f pq.1.2) pq.1.1

private abbrev idx {n : ℕ} (p q : ℕ) (h : p + q = n) : TotalCochainIndex n := ⟨(p, q), h⟩

private abbrev atDegree {n : ℕ} (pq : TotalCochainIndex n) :
    (∀ i : TotalCochainIndex n, ordinaryCochainFamily f U n i) →ₗ[R] ordinaryCochainFamily f U n pq :=
  LinearMap.proj pq

private def familyZeroEquiv :
    (∀ pq : TotalCochainIndex 0, ordinaryCochainFamily f U 0 pq) ≃ₗ[R] C0 f U := by
  refine LinearEquiv.ofBijective (atDegree f U (idx 0 0 rfl : TotalCochainIndex 0)) ⟨?_, ?_⟩
  · intro x y h
    funext pq
    obtain ⟨⟨p, q⟩, hpq⟩ := pq
    change p + q = 0 at hpq
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    exact h
  · intro z
    refine ⟨Pi.single (M := ordinaryCochainFamily f U 0) (idx 0 0 rfl) z, ?_⟩
    exact Pi.single_eq_same (idx 0 0 rfl) z

private def familyOneEquiv :
    (∀ pq : TotalCochainIndex 1, ordinaryCochainFamily f U 1 pq) ≃ₗ[R] C1 f U := by
  let π₀ := atDegree f U (idx 1 0 rfl : TotalCochainIndex 1)
  let π₁ := atDegree f U (idx 0 1 rfl : TotalCochainIndex 1)
  refine LinearEquiv.ofBijective (π₀.prod π₁) ⟨?_, ?_⟩
  · intro x y h
    funext pq
    obtain ⟨⟨p, q⟩, hpq⟩ := pq
    change p + q = 1 at hpq
    rcases (show (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro z
    refine ⟨Pi.single (M := ordinaryCochainFamily f U 1) (idx 1 0 rfl) z.1 +
      Pi.single (M := ordinaryCochainFamily f U 1) (idx 0 1 rfl) z.2, ?_⟩
    apply Prod.ext
    · change (Pi.single (M := ordinaryCochainFamily f U 1) (idx 1 0 rfl) z.1) (idx 1 0 rfl) +
        (Pi.single (M := ordinaryCochainFamily f U 1) (idx 0 1 rfl) z.2) (idx 1 0 rfl) = z.1
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (idx 1 0 rfl : TotalCochainIndex 1)
        ≠ idx 0 1 rfl), add_zero]
    · change (Pi.single (M := ordinaryCochainFamily f U 1) (idx 1 0 rfl) z.1) (idx 0 1 rfl) +
        (Pi.single (M := ordinaryCochainFamily f U 1) (idx 0 1 rfl) z.2) (idx 0 1 rfl) = z.2
      simp only [Pi.single_eq_of_ne (by decide : (idx 0 1 rfl : TotalCochainIndex 1) ≠ idx 1 0 rfl),
        Pi.single_eq_same, zero_add]

private def familyTwoEquiv :
    (∀ pq : TotalCochainIndex 2, ordinaryCochainFamily f U 2 pq) ≃ₗ[R] C2 f U := by
  let π₀ := atDegree f U (idx 2 0 rfl : TotalCochainIndex 2)
  let π₁ := atDegree f U (idx 1 1 rfl : TotalCochainIndex 2)
  let π₂ := atDegree f U (idx 0 2 rfl : TotalCochainIndex 2)
  refine LinearEquiv.ofBijective (π₀.prod (π₁.prod π₂)) ⟨?_, ?_⟩
  · intro x y h
    funext pq
    obtain ⟨⟨p, q⟩, hpq⟩ := pq
    change p + q = 2 at hpq
    rcases (show (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = 0 ∧ q = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg Prod.fst h
    · exact congrArg (fun z => z.2.1) h
    · exact congrArg (fun z => z.2.2) h
  · intro z
    let w := Pi.single (M := ordinaryCochainFamily f U 2) (idx 2 0 rfl) z.1 +
      Pi.single (M := ordinaryCochainFamily f U 2) (idx 1 1 rfl) z.2.1 +
      Pi.single (M := ordinaryCochainFamily f U 2) (idx 0 2 rfl) z.2.2
    refine ⟨w, ?_⟩
    change (w (idx 2 0 rfl), w (idx 1 1 rfl), w (idx 0 2 rfl)) = z
    have h01 : (idx 2 0 rfl : TotalCochainIndex 2) ≠ idx 1 1 rfl := by decide
    have h02 : (idx 2 0 rfl : TotalCochainIndex 2) ≠ idx 0 2 rfl := by decide
    have h12 : (idx 1 1 rfl : TotalCochainIndex 2) ≠ idx 0 2 rfl := by decide
    simp [w, Pi.single_eq_of_ne, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12]

private def familyThreeEquiv :
    (∀ pq : TotalCochainIndex 3, ordinaryCochainFamily f U 3 pq) ≃ₗ[R] C3 f U := by
  let π₀ := atDegree f U (idx 3 0 rfl : TotalCochainIndex 3)
  let π₁ := atDegree f U (idx 2 1 rfl : TotalCochainIndex 3)
  let π₂ := atDegree f U (idx 1 2 rfl : TotalCochainIndex 3)
  let π₃ := atDegree f U (idx 0 3 rfl : TotalCochainIndex 3)
  refine LinearEquiv.ofBijective (π₀.prod (π₁.prod (π₂.prod π₃))) ⟨?_, ?_⟩
  · intro x y h
    funext pq
    obtain ⟨⟨p, q⟩, hpq⟩ := pq
    change p + q = 3 at hpq
    rcases (show (p = 3 ∧ q = 0) ∨ (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 0 ∧ q = 3) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg Prod.fst h
    · exact congrArg (fun z => z.2.1) h
    · exact congrArg (fun z => z.2.2.1) h
    · exact congrArg (fun z => z.2.2.2) h
  · intro z
    let w := Pi.single (M := ordinaryCochainFamily f U 3) (idx 3 0 rfl) z.1 +
      Pi.single (M := ordinaryCochainFamily f U 3) (idx 2 1 rfl) z.2.1 +
      Pi.single (M := ordinaryCochainFamily f U 3) (idx 1 2 rfl) z.2.2.1 +
      Pi.single (M := ordinaryCochainFamily f U 3) (idx 0 3 rfl) z.2.2.2
    refine ⟨w, ?_⟩
    change (w (idx 3 0 rfl), w (idx 2 1 rfl), w (idx 1 2 rfl), w (idx 0 3 rfl)) = z
    have h01 : (idx 3 0 rfl : TotalCochainIndex 3) ≠ idx 2 1 rfl := by decide
    have h02 : (idx 3 0 rfl : TotalCochainIndex 3) ≠ idx 1 2 rfl := by decide
    have h03 : (idx 3 0 rfl : TotalCochainIndex 3) ≠ idx 0 3 rfl := by decide
    have h12 : (idx 2 1 rfl : TotalCochainIndex 3) ≠ idx 1 2 rfl := by decide
    have h13 : (idx 2 1 rfl : TotalCochainIndex 3) ≠ idx 0 3 rfl := by decide
    have h23 : (idx 1 2 rfl : TotalCochainIndex 3) ≠ idx 0 3 rfl := by decide
    simp [w, Pi.single_eq_of_ne, h01, h02, h03, h12, h13, h23,
      Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23]

local notation "K" => ordinaryDeRhamBicomplex f U

/-- The degree-zero term of the total complex in the function cochains. -/
def ordinaryTotalZeroEquiv : ((K).total up).X 0 ≃ₗ[R] C0 f U :=
  (totalCochainCoordinates K 0).trans (familyZeroEquiv f U)

/-- The degree-one term of the total complex, in the original cochain coordinates. -/
def ordinaryTotalOneEquiv : ((K).total up).X 1 ≃ₗ[R] C1 f U :=
  (totalCochainCoordinates K 1).trans (familyOneEquiv f U)

/-- The degree-two term of the total complex, in the original cochain coordinates. -/
def ordinaryTotalTwoEquiv : ((K).total up).X 2 ≃ₗ[R] C2 f U :=
  (totalCochainCoordinates K 2).trans (familyTwoEquiv f U)

/-- The degree-three term of the total complex, in the original cochain coordinates. -/
def ordinaryTotalThreeEquiv : ((K).total up).X 3 ≃ₗ[R] C3 f U :=
  (totalCochainCoordinates K 3).trans (familyThreeEquiv f U)

private lemma totalD_apply_ι (n p q : ℕ) (h : p + q = n) (x : ((K).X p).X q) :
    ((K).total up).d n (n + 1) ((K).ιTotal up p q n h x) =
      (K).ιTotal up (p + 1) q (n + 1) (by change p + 1 + q = n + 1; omega) (((K).d p (p + 1)).f q x) +
      (-1 : ℤ) ^ p •
        (K).ιTotal up p (q + 1) (n + 1) (by change p + (q + 1) = n + 1; omega) (((K).X p).d q (q + 1) x) :=
  ConcreteCategory.congr_hom (ιTotal_d_cochain K n (idx p q h)) x

private lemma coordinates_apply_ι (n p q : ℕ) (h : p + q = n) (x : ((K).X p).X q) :
    totalCochainCoordinates K n ((K).ιTotal up p q n h x) =
      Pi.single (M := ordinaryCochainFamily f U n) (idx p q h) x :=
  totalCochainCoordinates_ι K n (idx p q h) x

private lemma familyZeroEquiv_single (x : C0 f U) :
    familyZeroEquiv f U (Pi.single (M := ordinaryCochainFamily f U 0) (idx 0 0 rfl) x) = x := by
  change Pi.single (M := ordinaryCochainFamily f U 0) (idx 0 0 rfl) x (idx 0 0 rfl) = x
  exact Pi.single_eq_same _ _

private lemma familyOneEquiv_single (b : TotalCochainIndex 1) (x : ordinaryCochainFamily f U 1 b) :
    familyOneEquiv f U (Pi.single (M := ordinaryCochainFamily f U 1) b x) =
      ((Pi.single (M := ordinaryCochainFamily f U 1) b x) (idx 1 0 rfl),
        (Pi.single (M := ordinaryCochainFamily f U 1) b x) (idx 0 1 rfl)) := rfl

private lemma familyTwoEquiv_single (b : TotalCochainIndex 2) (x : ordinaryCochainFamily f U 2 b) :
    familyTwoEquiv f U (Pi.single (M := ordinaryCochainFamily f U 2) b x) =
      ((Pi.single (M := ordinaryCochainFamily f U 2) b x) (idx 2 0 rfl),
        (Pi.single (M := ordinaryCochainFamily f U 2) b x) (idx 1 1 rfl),
        (Pi.single (M := ordinaryCochainFamily f U 2) b x) (idx 0 2 rfl)) := rfl

private lemma familyThreeEquiv_single (b : TotalCochainIndex 3) (x : ordinaryCochainFamily f U 3 b) :
    familyThreeEquiv f U (Pi.single (M := ordinaryCochainFamily f U 3) b x) =
      ((Pi.single (M := ordinaryCochainFamily f U 3) b x) (idx 3 0 rfl),
        (Pi.single (M := ordinaryCochainFamily f U 3) b x) (idx 2 1 rfl),
        (Pi.single (M := ordinaryCochainFamily f U 3) b x) (idx 1 2 rfl),
        (Pi.single (M := ordinaryCochainFamily f U 3) b x) (idx 0 3 rfl)) := rfl

private lemma single_idx_eq_zero {n p q p' q' : ℕ} (h : p + q = n) (h' : p' + q' = n)
    (x : ordinaryCochainFamily f U n (idx p q h)) (hne : q' ≠ q) :
    Pi.single (M := ordinaryCochainFamily f U n) (idx p q h) x (idx p' q' h') = 0 :=
  Pi.single_eq_of_ne (fun e : idx p' q' h' = idx p q h =>
    hne (congrArg (fun b : TotalCochainIndex n => b.1.2) e)) x

lemma ordinaryTotalOneEquiv_d :
    (ordinaryTotalZeroEquiv f U).toModuleIso.hom ≫ ModuleCat.ofHom (D0 f U) =
      ((K).total up).d 0 1 ≫ (ordinaryTotalOneEquiv f U).toModuleIso.hom := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = 0 at hpq
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change D0 f U (ordinaryTotalZeroEquiv f U ((K).ιTotal up 0 0 0 hpq x)) =
    ordinaryTotalOneEquiv f U (((K).total up).d 0 1 ((K).ιTotal up 0 0 0 hpq x))
  simp [totalD_apply_ι, ordinaryTotalZeroEquiv, ordinaryTotalOneEquiv, coordinates_apply_ι,
    ordinaryDeRhamBicomplex_cechD, ordinaryDeRhamBicomplex_exterior_zero]
  erw [familyZeroEquiv_single, familyOneEquiv_single, familyOneEquiv_single]
  simp (disch := decide) [single_idx_eq_zero, ordinaryDeRhamForms]
  exact ⟨rfl, rfl⟩

lemma ordinaryTotalTwoEquiv_d :
    (ordinaryTotalOneEquiv f U).toModuleIso.hom ≫ ModuleCat.ofHom (D1 f U) =
      ((K).total up).d 1 2 ≫ (ordinaryTotalTwoEquiv f U).toModuleIso.hom := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = 1 at hpq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change D1 f U (ordinaryTotalOneEquiv f U ((K).ιTotal up p q 1 hpq x)) =
    ordinaryTotalTwoEquiv f U (((K).total up).d 1 2 ((K).ιTotal up p q 1 hpq x))
  rcases (show (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp (disch := decide) [totalD_apply_ι, ordinaryTotalOneEquiv, ordinaryTotalTwoEquiv,
      coordinates_apply_ι,
      ordinaryDeRhamBicomplex_cechD, ordinaryDeRhamBicomplex_exterior_zero,
      ordinaryDeRhamBicomplex_exterior_one]
    erw [familyOneEquiv_single, familyTwoEquiv_single, familyTwoEquiv_single]
    simp (disch := decide) [single_idx_eq_zero]
    exact ⟨rfl, rfl⟩

lemma ordinaryTotalThreeEquiv_d :
    (ordinaryTotalTwoEquiv f U).toModuleIso.hom ≫ ModuleCat.ofHom (D2 f U) =
      ((K).total up).d 2 3 ≫ (ordinaryTotalThreeEquiv f U).toModuleIso.hom := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = 2 at hpq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change D2 f U (ordinaryTotalTwoEquiv f U ((K).ιTotal up p q 2 hpq x)) =
    ordinaryTotalThreeEquiv f U (((K).total up).d 2 3 ((K).ιTotal up p q 2 hpq x))
  rcases (show (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = 0 ∧ q = 2) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp (disch := decide) [totalD_apply_ι, ordinaryTotalTwoEquiv, ordinaryTotalThreeEquiv,
      coordinates_apply_ι,
      ordinaryDeRhamBicomplex_cechD, ordinaryDeRhamBicomplex_exterior_zero,
      ordinaryDeRhamBicomplex_exterior_one, ordinaryDeRhamBicomplex_exterior_two]
    erw [familyTwoEquiv_single, familyThreeEquiv_single, familyThreeEquiv_single]
    simp (disch := decide) [single_idx_eq_zero]
    exact ⟨rfl, rfl⟩

/-- The first two differentials in the explicit cochain coordinates. -/
def deRhamOneShortComplex : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom (D0 f U)) (ModuleCat.ofHom (D1 f U))
    (ModuleCat.hom_ext (D1_comp_D0 f U))

private def ordinaryOneShortComplexIso :
    ((K).total up).sc' 0 1 2 ≅ deRhamOneShortComplex f U :=
  ShortComplex.isoMk (ordinaryTotalZeroEquiv f U).toModuleIso (ordinaryTotalOneEquiv f U).toModuleIso
    (ordinaryTotalTwoEquiv f U).toModuleIso (ordinaryTotalOneEquiv_d f U) (ordinaryTotalTwoEquiv_d f U)

/-- The homogeneous total complex and the explicit cochain complex agree
on the three terms computing degree-one cohomology. -/
def exteriorOneShortComplexIso :
    (exteriorCechTotal f U).sc' 0 1 2 ≅ deRhamOneShortComplex f U :=
  (HomologicalComplex.shortComplexFunctor' _ up 0 1 2).mapIso
    (exteriorOrdinaryTotalIso f U) ≪≫ ordinaryOneShortComplexIso f U

lemma exteriorOneShortComplexIso_ι₀ :
    (exteriorCechBicomplex f U).ιTotal up 0 0 0 rfl ≫
        (exteriorOneShortComplexIso f U).hom.τ₁ =
      ModuleCat.ofHom (cochainMap U (exteriorFormsZeroIso f).hom 0) := by
  let ψ : exteriorCechBicomplex f U ⟶ K := (HomologicalComplex₂.flipFunctor _ up up).map
    (((moduleCechComplex U).mapHomologicalComplex up).map (exteriorOrdinaryComplexIso f).hom)
  change (exteriorCechBicomplex f U).ιTotal up 0 0 0 rfl ≫
      (HomologicalComplex₂.total.map ψ up).f 0 ≫ (ordinaryTotalZeroEquiv f U).toModuleIso.hom = _
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  have e : (K).ιTotal up 0 0 0 rfl ≫ (ordinaryTotalZeroEquiv f U).toModuleIso.hom = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ordinaryTotalZeroEquiv f U ((K).ιTotal up 0 0 0 rfl x) = x
    exact (congrArg (familyZeroEquiv f U) (coordinates_apply_ι f U 0 0 0 rfl x)).trans
      (familyZeroEquiv_single f U x)
  rw [e, Category.comp_id]
  rfl

lemma exteriorOneShortComplexIso_ι₁₀ :
    (exteriorCechBicomplex f U).ιTotal up 1 0 1 rfl ≫
        (exteriorOneShortComplexIso f U).hom.τ₂ =
      ModuleCat.ofHom ((LinearMap.inl R _ _).comp (cochainMap U (exteriorFormsZeroIso f).hom 1)) := by
  change (exteriorCechBicomplex f U).ιTotal up 1 0 1 rfl ≫
      (exteriorOrdinaryTotalIso f U).hom.f 1 ≫ (ordinaryTotalOneEquiv f U).toModuleIso.hom = _
  rw [ιTotal_exteriorOrdinaryTotalIso_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let z := cochainMap U (exteriorFormsZeroIso f).hom 1 x
  change ordinaryTotalOneEquiv f U ((K).ιTotal up 1 0 1 rfl z) = (z, 0)
  rw [ordinaryTotalOneEquiv, LinearEquiv.trans_apply, coordinates_apply_ι]
  erw [familyOneEquiv_single]
  rw [Pi.single_eq_same, single_idx_eq_zero (hne := by decide)]

lemma exteriorOneShortComplexIso_ι₀₁ :
    (exteriorCechBicomplex f U).ιTotal up 0 1 1 rfl ≫
        (exteriorOneShortComplexIso f U).hom.τ₂ =
      ModuleCat.ofHom ((LinearMap.inr R _ _).comp (cochainMap U (exteriorFormsOneIso f).hom 0)) := by
  change (exteriorCechBicomplex f U).ιTotal up 0 1 1 rfl ≫
      (exteriorOrdinaryTotalIso f U).hom.f 1 ≫ (ordinaryTotalOneEquiv f U).toModuleIso.hom = _
  rw [ιTotal_exteriorOrdinaryTotalIso_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let z := cochainMap U (exteriorFormsOneIso f).hom 0 x
  change ordinaryTotalOneEquiv f U ((K).ιTotal up 0 1 1 rfl z) = (0, z)
  rw [ordinaryTotalOneEquiv, LinearEquiv.trans_apply, coordinates_apply_ι]
  erw [familyOneEquiv_single]
  rw [Pi.single_eq_same, single_idx_eq_zero (hne := by decide)]

/-- The cycles of the homogeneous total complex in degree one are the
explicit degree-one cocycles. -/
def exteriorCechTotalCyclesOneIso :
    (exteriorCechTotal f U).cycles 1 ≅ ModuleCat.of R (cocycles f U) :=
  cochainShortCyclesIso (exteriorCechTotal f U) 0 (exteriorOneShortComplexIso f U)

lemma iCycles_exteriorCechTotalCyclesOneIso_inv (x : cocycles f U) :
    (exteriorCechTotal f U).iCycles 1 ((exteriorCechTotalCyclesOneIso f U).inv x) =
      (exteriorOneShortComplexIso f U).inv.τ₂ x.val :=
  ConcreteCategory.congr_hom
    (cochainShortCyclesIso_inv_i (exteriorCechTotal f U) 0 (exteriorOneShortComplexIso f U)) x

/-- The degree-one cohomology of the homogeneous total complex is the
explicit de Rham module of one-cocycles modulo total boundaries. -/
def exteriorCechTotalH1Iso [Smooth f] [IsSeparated f] [Finite U.I₀] :
    (exteriorCechTotal f U).homology 1 ≅ ModuleCat.of R (H1 f U) :=
  cochainShortHomologyIso (exteriorCechTotal f U) 0 (exteriorOneShortComplexIso f U)

lemma exteriorCechTotalH1Iso_homologyπ [Smooth f] [IsSeparated f] [Finite U.I₀]
    (x : (exteriorCechTotal f U).cycles 1) :
    (exteriorCechTotalH1Iso f U).hom ((exteriorCechTotal f U).homologyπ 1 x) =
      (boundaries f U).mkQ ((exteriorCechTotalCyclesOneIso f U).hom x) :=
  ConcreteCategory.congr_hom
    (cochainShortHomologyIso_homologyπ (exteriorCechTotal f U) 0
      (exteriorOneShortComplexIso f U)) x

/-- The two explicit differentials computing degree-two de Rham cohomology. -/
def deRhamTwoShortComplex : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom (D1 f U)) (ModuleCat.ofHom (D2 f U))
    (ModuleCat.hom_ext (D2_comp_D1 f U))

private def ordinaryTwoShortComplexIso :
    ((K).total up).sc' 1 2 3 ≅ deRhamTwoShortComplex f U :=
  ShortComplex.isoMk (ordinaryTotalOneEquiv f U).toModuleIso (ordinaryTotalTwoEquiv f U).toModuleIso
    (ordinaryTotalThreeEquiv f U).toModuleIso
    (ordinaryTotalTwoEquiv_d f U) (ordinaryTotalThreeEquiv_d f U)

/-- The homogeneous total complex and the explicit cochain complex agree
on the three terms computing degree-two cohomology. -/
def exteriorTwoShortComplexIso :
    (exteriorCechTotal f U).sc' 1 2 3 ≅ deRhamTwoShortComplex f U :=
  (HomologicalComplex.shortComplexFunctor' _ up 1 2 3).mapIso
    (exteriorOrdinaryTotalIso f U) ≪≫ ordinaryTwoShortComplexIso f U

private lemma exteriorTwoShortComplexIso_ι (p q : ℕ) (h : p + q = 2)
    (x : ((exteriorCechBicomplex f U).X p).X q) :
    (exteriorTwoShortComplexIso f U).hom.τ₂ ((exteriorCechBicomplex f U).ιTotal up p q 2 h x) =
      familyTwoEquiv f U (Pi.single (M := ordinaryCochainFamily f U 2) (idx p q h)
        (cochainMap U (exteriorOrdinaryIso f q).hom p x)) := by
  change ordinaryTotalTwoEquiv f U
    ((exteriorOrdinaryTotalIso f U).hom.f 2 ((exteriorCechBicomplex f U).ιTotal up p q 2 h x)) = _
  rw [← ConcreteCategory.comp_apply, ιTotal_exteriorOrdinaryTotalIso, ConcreteCategory.comp_apply]
  exact congrArg (familyTwoEquiv f U) (coordinates_apply_ι f U 2 p q h _)

/-- The degree-two function summand maps to the function component. -/
lemma exteriorTwoShortComplexIso_ι₂₀
    (x : Cochains U (exteriorForms f 0) 2) :
    (exteriorTwoShortComplexIso f U).hom.τ₂ ((exteriorCechBicomplex f U).ιTotal up 2 0 2 rfl x) =
      ((cochainMap U (exteriorFormsZeroIso f).hom 2 x, 0, 0) : C2 f U) := by
  rw [exteriorTwoShortComplexIso_ι, familyTwoEquiv_single, Pi.single_eq_same,
    single_idx_eq_zero (hne := by decide), single_idx_eq_zero (hne := by decide)]
  rfl

/-- The overlap one-form summand maps to the one-form component. -/
lemma exteriorTwoShortComplexIso_ι₁₁
    (x : Cochains U (exteriorForms f 1) 1) :
    (exteriorTwoShortComplexIso f U).hom.τ₂ ((exteriorCechBicomplex f U).ιTotal up 1 1 2 rfl x) =
      ((0, cochainMap U (exteriorFormsOneIso f).hom 1 x, 0) : C2 f U) := by
  rw [exteriorTwoShortComplexIso_ι, familyTwoEquiv_single,
    single_idx_eq_zero (hne := by decide), Pi.single_eq_same, single_idx_eq_zero (hne := by decide)]
  rfl

/-- The degree-two exterior summand maps to the two-form component. -/
lemma exteriorTwoShortComplexIso_ι₀₂
    (x : Cochains U (exteriorForms f 2) 0) :
    (exteriorTwoShortComplexIso f U).hom.τ₂ ((exteriorCechBicomplex f U).ιTotal up 0 2 2 rfl x) =
      ((0, 0, cochainMap U (exteriorFormsTwoIso f).hom 0 x) : C2 f U) := by
  rw [exteriorTwoShortComplexIso_ι, familyTwoEquiv_single,
    single_idx_eq_zero (hne := by decide), single_idx_eq_zero (hne := by decide), Pi.single_eq_same]
  rfl

/-- The cycles of the homogeneous total complex in degree two are the
explicit degree-two cocycles. -/
def exteriorCechTotalCyclesTwoIso :
    (exteriorCechTotal f U).cycles 2 ≅ ModuleCat.of R (cocyclesTwo f U) :=
  cochainShortCyclesIso (exteriorCechTotal f U) 1 (exteriorTwoShortComplexIso f U)

lemma exteriorCechTotalCyclesTwoIso_hom_val (x : (exteriorCechTotal f U).cycles 2) :
    ((exteriorCechTotalCyclesTwoIso f U).hom x).val =
      (exteriorTwoShortComplexIso f U).hom.τ₂ ((exteriorCechTotal f U).iCycles 2 x) :=
  ConcreteCategory.congr_hom
    (cochainShortCyclesIso_hom_i (exteriorCechTotal f U) 1 (exteriorTwoShortComplexIso f U)) x

/-- The degree-two cohomology of the homogeneous total complex is the
explicit de Rham module of two-cocycles modulo total boundaries. -/
def exteriorCechTotalH2Iso [Smooth f] [IsSeparated f] [Finite U.I₀] :
    (exteriorCechTotal f U).homology 2 ≅ ModuleCat.of R (H2 f U) :=
  cochainShortHomologyIso (exteriorCechTotal f U) 1 (exteriorTwoShortComplexIso f U)

lemma exteriorCechTotalH2Iso_homologyπ [Smooth f] [IsSeparated f] [Finite U.I₀]
    (x : (exteriorCechTotal f U).cycles 2) :
    (exteriorCechTotalH2Iso f U).hom ((exteriorCechTotal f U).homologyπ 2 x) =
      (boundariesTwo f U).mkQ ((exteriorCechTotalCyclesTwoIso f U).hom x) :=
  ConcreteCategory.congr_hom
    (cochainShortHomologyIso_homologyπ (exteriorCechTotal f U) 1
      (exteriorTwoShortComplexIso f U)) x

end Langlands.AlgebraicGeometry.AffineCechDeRham
