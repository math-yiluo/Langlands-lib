import Langlands.Cohomology.ExactAdjunctionHomology
import Langlands.Cohomology.RightDerivedLinear
import Langlands.Cohomology.SiteCech.FiniteOpenCoverComparison
import Langlands.Cohomology.SiteCech.FiniteOpenCoverScalars
import Langlands.Cohomology.TopologicalCohomologyScalars
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-! # Canonical scalar extension on a finite acyclic cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex
open scoped ChangeOfRings TensorProduct

namespace Langlands.Cohomology.SiteCech

open Langlands.Sheaf TopologicalDerivedSections

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

variable {X : TopCat.{u}} {k : ℕ} (U : Fin k → Opens X)
  (hU : ∀ x : X, ∃ i : Fin k, x ∈ U i)
  {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

set_option hygiene false in
local notation "C(" L ")" => finiteOpenCoverCochains U hU L
set_option hygiene false in
local notation "termCoord(" L "," F "," n ")" => finiteOpenCoverCochainTermEquiv U hU L F n
set_option hygiene false in
local notation "Res" => ModuleCat.restrictScalars.{u} φ
set_option hygiene false in
local notation "Ext" => ModuleCat.extendScalars.{u, u, u} φ
set_option hygiene false in
local notation "resSheaf" => RestrictScalarsSheaf.functor (X := X) φ
set_option hygiene false in
local notation "Adj" => ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ

private def restrictCochainTermEquiv (B : ModuleSheaf X S) (n : ℕ) :
    ((C(R)).obj ((resSheaf).obj B)).X n ≃ₗ[R] (Res).obj (((C(S)).obj B).X n) where
  toFun x := (termCoord(S,B,n)).symm (termCoord(R,(resSheaf).obj B,n) x)
  invFun y := (termCoord(R,(resSheaf).obj B,n)).symm (termCoord(S,B,n) y)
  left_inv x := by simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  right_inv y := by simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  map_add' x y := by rw [map_add, map_add]
  map_smul' r x := by
    rw [map_smul]
    exact (termCoord(S,B,n)).symm.map_smul (φ r) _

private theorem restrictCochainTermEquiv_coordinates (B : ModuleSheaf X S) (n : ℕ)
    (x : ((C(R)).obj ((resSheaf).obj B)).X n) :
    termCoord(S,B,n) (restrictCochainTermEquiv U hU φ B n x) =
      termCoord(R,(resSheaf).obj B,n) x := by
  change termCoord(S,B,n) ((termCoord(S,B,n)).symm _) = _
  exact LinearEquiv.apply_symm_apply _ _

/-- The actual Čech complex of a finite open cover commutes with restriction of scalars. -/
def finiteOpenCoverRestrictCochainsIso :
    resSheaf ⋙ C(R) ≅ C(S) ⋙ (Res).mapHomologicalComplex (.up ℕ) :=
  NatIso.ofComponents (fun B => Hom.isoOfComponents
    (fun n => (restrictCochainTermEquiv U hU φ B n).toModuleIso) (by
      intro n n' hnn'
      change n + 1 = n' at hnn'
      subst n'
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply (termCoord(S,B,n + 1)).injective
      funext j
      change termCoord(S,B,n + 1)
          (((C(S)).obj B).d n (n + 1) (restrictCochainTermEquiv U hU φ B n x)) j =
        termCoord(S,B,n + 1) (restrictCochainTermEquiv U hU φ B (n + 1)
          (((C(R)).obj ((resSheaf).obj B)).d n (n + 1) x)) j
      rw [restrictCochainTermEquiv_coordinates, finiteOpenCoverCochainTermEquiv_d,
        finiteOpenCoverCochainTermEquiv_d, restrictCochainTermEquiv_coordinates]
      rfl)) (by
    intro B B' g
    ext1 n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (termCoord(S,B',n)).injective
    funext j
    change termCoord(S,B',n) (restrictCochainTermEquiv U hU φ B' n
        (((C(R)).map ((resSheaf).map g)).f n x)) j =
      termCoord(S,B',n) (((C(S)).map g).f n (restrictCochainTermEquiv U hU φ B n x)) j
    rw [restrictCochainTermEquiv_coordinates, finiteOpenCoverCochainTermEquiv_map,
      finiteOpenCoverCochainTermEquiv_map, restrictCochainTermEquiv_coordinates]
    rfl)

set_option hygiene false in
local notation "adjComplex" => extendRestrictScalarsComplexAdjunction (.up ℕ) φ
set_option hygiene false in
local notation "V(" n "," j ")" => (finiteOpenCoverCechPresentation U hU).index n j
set_option hygiene false in
local notation "sec(" F "," O ")" => (F).obj.obj (op O)

/-- The adjunct of a sheaf map on the sections of an open set. -/
def sectionScalarExtensionMap {A : ModuleSheaf X R} {B : ModuleSheaf X S}
    (f : A ⟶ (resSheaf).obj B) (O : Opens X) :
    (Ext).obj sec(A,O) ⟶ sec(B,O) :=
  ((Adj).homEquiv _ _).symm (f.hom.app (op O))

private def cechIntoRestriction {A : ModuleSheaf X R} {B : ModuleSheaf X S}
    (f : A ⟶ (resSheaf).obj B) :
    (C(R)).obj A ⟶ ((Res).mapHomologicalComplex (.up ℕ)).obj ((C(S)).obj B) :=
  (C(R)).map f ≫ (finiteOpenCoverRestrictCochainsIso U hU φ).hom.app B

private theorem isIso_cechAdjunct {A : ModuleSheaf X R} {B : ModuleSheaf X S}
    (f : A ⟶ (resSheaf).obj B)
    (hf : ∀ n j, IsIso (sectionScalarExtensionMap φ f V(n,j))) :
    IsIso (((adjComplex).homEquiv _ _).symm (cechIntoRestriction U hU φ f)) := by
  let g := ((adjComplex).homEquiv _ _).symm (cechIntoRestriction U hU φ f)
  have hg : (adjComplex).unit.app ((C(R)).obj A) ≫ ((Res).mapHomologicalComplex _).map g =
      cechIntoRestriction U hU φ f :=
    ((adjComplex).homEquiv _ _).apply_symm_apply (cechIntoRestriction U hU φ f)
  have htmul (n : ℕ) (x : ((C(R)).obj A).X n) :
      g.f n ((1 : S) ⊗ₜ[R,φ] x) = (cechIntoRestriction U hU φ f).f n x := by
    have h := ConcreteCategory.congr_hom (congrArg (fun p => p.f n) hg) x
    exact h
  have hSection (n : ℕ) (j : Fin ((finiteOpenCoverCechPresentation U hU).size n))
      (x : sec(A,V(n,j))) :
      sectionScalarExtensionMap φ f V(n,j) ((1 : S) ⊗ₜ[R,φ] x) = f.hom.app (op V(n,j)) x :=
    ConcreteCategory.congr_hom
      (((Adj).homEquiv _ _).apply_symm_apply (f.hom.app (op V(n,j)))) x
  have (n : ℕ) : IsIso (g.f n) := by
    have (j : Fin ((finiteOpenCoverCechPresentation U hU).size n)) :=
      hf n j
    let e := (finiteOpenCoverScalarCoordinates U hU φ A n).trans
      ((LinearEquiv.piCongrRight fun j => (asIso (sectionScalarExtensionMap φ f V(n,j))).toLinearEquiv).trans
        (termCoord(S,B,n)).symm)
    convert (inferInstance : IsIso e.toModuleIso.hom) using 1
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    apply (termCoord(S,B,n)).injective
    funext j
    let z : (Ext).obj (((C(R)).obj A).X n) := (1 : S) ⊗ₜ[R,φ] x
    change termCoord(S,B,n) (g.f n z) j = termCoord(S,B,n) (e z) j
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.piCongrRight_apply]
    change termCoord(S,B,n) (g.f n z) j =
      sectionScalarExtensionMap φ f V(n,j) (finiteOpenCoverScalarCoordinates U hU φ A n z j)
    rw [show z = (1 : S) ⊗ₜ[R,φ] x from rfl, htmul, finiteOpenCoverScalarCoordinates_tmul, hSection]
    change termCoord(S,B,n)
      (restrictCochainTermEquiv U hU φ B n (((C(R)).map f).f n x)) j = _
    rw [restrictCochainTermEquiv_coordinates, finiteOpenCoverCochainTermEquiv_map]
  exact Hom.isIso_of_components g

private instance : (Res).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro D hD
  rw [ShortComplex.moduleCat_exact_iff] at hD ⊢
  exact hD

private instance : PreservesFiniteLimits (Res) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

private instance : PreservesFiniteColimits (Res) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

set_option hygiene false in
local notation "CH(" L "," q ")" => ComplexDerivedComparison.complexH (C(L)) q
set_option hygiene false in
local notation "H(" L "," q ")" => ordinaryCohomology X L q
set_option hygiene false in
local notation "good(" L ")" => ComplexDerivedComparison.TermAcyclic (C(L))

private def restrictCechHomologyIso (q : ℕ) :
    resSheaf ⋙ CH(R,q) ≅ CH(S,q) ⋙ Res :=
  Functor.isoWhiskerRight (finiteOpenCoverRestrictCochainsIso U hU φ) (homologyFunctor _ _ q) ≪≫
    Functor.isoWhiskerLeft (C(S)) (DerivedPlus.mapHomologicalComplexHomologyIso Res (.up ℕ) q)

private def scalarCechTargetIsoR (q : ℕ) (B : ModuleSheaf X S)
    (hB : good(R) ((resSheaf).obj B)) :
    (Res).obj ((CH(S,q)).obj B) ≅ (Res).obj ((H(S,q)).obj B) :=
  (restrictCechHomologyIso U hU φ q).symm.app B ≪≫
    (finiteOpenCoverCohomologyIso U hU R q).app ⟨_, hB⟩ ≪≫
    (cohomologyRestrictScalarsIso φ X q).symm.app B

private theorem scalarCechTargetIsoR_naturality (q : ℕ) {B B' : ModuleSheaf X S}
    (hB : good(R) ((resSheaf).obj B)) (hB' : good(R) ((resSheaf).obj B')) (g : B ⟶ B') :
    (Res).map ((CH(S,q)).map g) ≫ (scalarCechTargetIsoR U hU φ q B' hB').hom =
      (scalarCechTargetIsoR U hU φ q B hB).hom ≫ (Res).map ((H(S,q)).map g) := by
  simp only [scalarCechTargetIsoR, Iso.trans_hom, Category.assoc]
  erw [(restrictCechHomologyIso U hU φ q).inv.naturality_assoc g]
  erw [(finiteOpenCoverCohomologyIso U hU R q).hom.naturality_assoc
    (ObjectProperty.homMk ((resSheaf).map g) : (⟨_, hB⟩ : (good(R)).FullSubcategory) ⟶ ⟨_, hB'⟩)]
  erw [(cohomologyRestrictScalarsIso φ X q).inv.naturality g]
  rfl

private instance topologicalModuleSheafLinear : Linear S (TopCat.Sheaf (ModuleCat.{u} S) X) :=
  inferInstanceAs (Linear S (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} S)))

private instance cechLinear : (C(S)).Linear S where
  map_smul {_ _ f} s := by
    ext n x
    change x ≫ (s • f) = s • (x ≫ f)
    rw [Linear.comp_smul]

private instance ordinarySectionsLinear :
    (Langlands.Sheaf.CompactSupport.globalSections (X := X) (R := S)).Linear S where
  map_smul _ _ := rfl

private instance ordinaryCohomologyLinear (q : ℕ) : (H(S,q)).Linear S := by
  unfold ordinaryCohomology
  infer_instance

/-- The two Čech models for the target are compared over the smaller ring.
Naturality for scalar multiplication makes the resulting isomorphism linear
over the larger ring. -/
private def scalarCechTargetIso (q : ℕ) (B : ModuleSheaf X S)
    (hB : good(R) ((resSheaf).obj B)) : (CH(S,q)).obj B ≅ (H(S,q)).obj B := by
  let e := scalarCechTargetIsoR U hU φ q B hB
  let m : (CH(S,q)).obj B →ₗ[S] (H(S,q)).obj B :=
    { toFun := e.hom
      map_add' := map_add e.hom.hom
      map_smul' := fun s x => by
        have h := scalarCechTargetIsoR_naturality U hU φ q hB hB (s • 𝟙 B)
        have hC : (CH(S,q)).map (s • 𝟙 B) = s • 𝟙 _ := by
          rw [Functor.map_smul, (CH(S,q)).map_id]
        have hH : (H(S,q)).map (s • 𝟙 B) = s • 𝟙 _ := by
          rw [Functor.map_smul, (H(S,q)).map_id]
        rw [hC, hH] at h
        exact ConcreteCategory.congr_hom h x }
  exact (LinearEquiv.ofBijective m (ConcreteCategory.bijective_of_isIso e.hom)).toModuleIso

/-- A finite open cover detects when the canonical cohomology scalar-extension map
is invertible. It suffices that the two sheaves over the smaller ring are acyclic
for the Čech term functors and the adjunct is invertible on every intersection. -/
theorem isIso_cohomologyScalarExtensionMap_of_finiteOpenCover [PreservesFiniteLimits (Ext)]
    {A : ModuleSheaf X R} {B : ModuleSheaf X S}
    (f : A ⟶ (resSheaf).obj B) (q : ℕ)
    (hA : good(R) A) (hB : good(R) ((resSheaf).obj B))
    (hf : ∀ n j, IsIso (sectionScalarExtensionMap φ f V(n,j))) :
    IsIso (cohomologyScalarExtensionMap φ X q f) := by
  let e := finiteOpenCoverCohomologyIso U hU R q
  let eA : (CH(R,q)).obj A ≅ (H(R,q)).obj A := e.app ⟨A, hA⟩
  let eB := scalarCechTargetIso U hU φ q B hB
  let η := restrictCechHomologyIso U hU φ q
  let t := cechIntoRestriction U hU φ f
  let g := ExactAdjunction.homologyAdjunct Adj t q
  have : IsIso g := by
    have : IsIso (((complexAdjunction (Adj) (.up ℕ)).homEquiv _ _).symm t) :=
      isIso_cechAdjunct U hU φ f hf
    dsimp only [g]
    rw [ExactAdjunction.homologyAdjunct_eq]
    infer_instance
  have hAdj : (Adj).homEquiv _ _ g = (CH(R,q)).map f ≫ η.hom.app B := by
    change (Adj).homEquiv _ _ (((Adj).homEquiv _ _).symm _) = _
    rw [Equiv.apply_symm_apply]
    change (homologyFunctor (ModuleCat.{u} R) (.up ℕ) q).map
          ((C(R)).map f ≫ (finiteOpenCoverRestrictCochainsIso U hU φ).hom.app B) ≫
        (DerivedComparison.mapHomologyIso Res ((C(S)).obj B) q).hom = _
    rw [Functor.map_comp, Category.assoc]
    rfl
  have hBmap : (Res).map eB.hom = (scalarCechTargetIsoR U hU φ q B hB).hom := rfl
  have h : cohomologyScalarExtensionMap φ X q f = (Ext).map eA.inv ≫ g ≫ eB.hom := by
    apply ((Adj).homEquiv _ _).injective
    rw [cohomologyScalarExtensionMap, Equiv.apply_symm_apply,
      Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    erw [hAdj, hBmap]
    simp only [Category.assoc]
    change _ = eA.inv ≫ (CH(R,q)).map f ≫
      (η.app B).hom ≫ ((η.app B).inv ≫
        (e.app ⟨_, hB⟩).hom ≫ (cohomologyRestrictScalarsIso φ X q).inv.app B)
    rw [Iso.hom_inv_id_assoc]
    have hNat : (CH(R,q)).map f ≫ (e.app ⟨_, hB⟩).hom =
        eA.hom ≫ (H(R,q)).map f :=
      e.hom.naturality
        (ObjectProperty.homMk f : (⟨A, hA⟩ : (good(R)).FullSubcategory) ⟶ ⟨_, hB⟩)
    erw [reassoc_of% hNat, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

end Langlands.Cohomology.SiteCech
