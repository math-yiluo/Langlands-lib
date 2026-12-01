import Langlands.AlgebraicGeometry.AffineDeRhamBicomplex
import Langlands.AlgebraicGeometry.AffineCoverPreimages
import Langlands.AlgebraicGeometry.AffineCechFunctionBaseChange
import Langlands.AlgebraicGeometry.Picard.FieldTwoAxisH1Injectivity.ProductCover
import Langlands.Cohomology.Bicosimplicial.AlexanderWhitney

/-! # Alexander–Whitney comparison on the affine product cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicTopology Langlands.Cohomology
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024
set_option maxHeartbeats 750000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

section ProductOpenCover

open Langlands.AlgebraicGeometry.Picard.FieldTwoAxisH1Injectivity
  (isAffineOpen_prodOpen iSup_prodOpen_eq_top)

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
  (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)

include hP in
private lemma productCover_affine (ij : U.I₀ × V.I₀) :
    IsAffineOpen (p₁ ⁻¹ᵁ coverOpens U ij.1 ⊓ p₂ ⁻¹ᵁ coverOpens V ij.2) :=
  isAffineOpen_prodOpen hP (isAffineOpen_opensRange (U.f ij.1)) (isAffineOpen_opensRange (V.f ij.2))

private lemma productCover_top :
    (⨆ ij : U.I₀ × V.I₀, p₁ ⁻¹ᵁ coverOpens U ij.1 ⊓ p₂ ⁻¹ᵁ coverOpens V ij.2) = ⊤ :=
  top_le_iff.mp (iSup_prodOpen_eq_top
    (U := coverOpens U) (V := coverOpens V)
    (p₁ := p₁) (p₂ := p₂) U.openCover.iSup_opensRange.ge V.openCover.iSup_opensRange.ge)

/-- The actual affine cover of a fibre product by products of the chart opens. -/
abbrev productAffineCover : Scheme.AffineOpenCover.{u} P :=
  affineCoverOfOpens (fun ij : U.I₀ × V.I₀ =>
    p₁ ⁻¹ᵁ coverOpens U ij.1 ⊓ p₂ ⁻¹ᵁ coverOpens V ij.2)
    (productCover_affine hP U V) (productCover_top (p₁ := p₁) (p₂ := p₂) U V)

@[simp]
lemma coverOpens_productAffineCover (ij : U.I₀ × V.I₀) :
    coverOpens (productAffineCover hP U V) ij = p₁ ⁻¹ᵁ coverOpens U ij.1 ⊓ p₂ ⁻¹ᵁ coverOpens V ij.2 :=
  coverOpens_affineCoverOfOpens _ (productCover_affine hP U V)
    (productCover_top (p₁ := p₁) (p₂ := p₂) U V) ij

instance [Finite U.I₀] [Finite V.I₀] : Finite (productAffineCover hP U V).I₀ :=
  inferInstanceAs (Finite (U.I₀ × V.I₀))

end ProductOpenCover

section Presheaves

variable {R : Type u} [CommRing R] {P : Scheme.{u}} {I J : Type u}
  (A : I → P.Opens) (B : J → P.Opens)

private abbrev Presheaf := (Opens P)ᵒᵖ ⥤ ModuleCat.{u} R

/-- The bicosimplicial module of Čech cochains for two families,
functorial in the coefficient presheaf. -/
def biCechCosimplicial : Presheaf (R := R) (P := P) ⥤
    (SimplexCategory × SimplexCategory ⥤ ModuleCat.{u} R) where
  obj F := Cech.productCosimplicial A B F
  map η := Cech.productCosimplicialMap A B η
  map_id F := by
    apply NatTrans.ext
    funext pq
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext s t
    rfl
  map_comp η θ := by
    apply NatTrans.ext
    funext pq
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext s t
    rfl

private lemma biCechCosimplicial_map_zero (F G : Presheaf (R := R) (P := P)) :
    (biCechCosimplicial A B).map (0 : F ⟶ G) = 0 := by
  apply NatTrans.ext
  funext pq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext s t
  rfl

/-- The total complex of the two Čech directions, functorial in the
coefficient presheaf. -/
abbrev biCechTotalComplex :
    Presheaf (R := R) (P := P) ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  biCechCosimplicial A B ⋙ Bicosimplicial.totalComplexFunctor R

instance : (biCechTotalComplex (R := R) A B).PreservesZeroMorphisms where
  map_zero F G := by
    change Bicosimplicial.totalComplexMap ((biCechCosimplicial A B).map (0 : F ⟶ G)) = 0
    rw [biCechCosimplicial_map_zero]
    apply HomologicalComplex.hom_ext
    intro n
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    rw [HomologicalComplex₂.ιTotal_map, HomologicalComplex.zero_f, comp_zero]
    change ((0 : Cech.productCosimplicial A B F ⟶ Cech.productCosimplicial A B G).app _) ≫ _ = 0
    simp

local notation "paired" => (fun ij : I × J => A (Prod.fst ij) ⊓ B (Prod.snd ij))

private def pairedDiagonalIso (F : Presheaf (R := R) (P := P)) :
    Bicosimplicial.diagonalComplex (Cech.productCosimplicial A B F) ≅
      (moduleCechComplexOfFamily paired).obj F :=
  (alternatingCofaceMapComplex _).mapIso
    (Cech.productCosimplicialDiagonalIso A B F)

private lemma pairedDiagonalIso_natural {F G : Presheaf (R := R) (P := P)} (η : F ⟶ G) :
    Bicosimplicial.diagonalComplexMap (Cech.productCosimplicialMap A B η) ≫
        (pairedDiagonalIso A B G).hom =
      (pairedDiagonalIso A B F).hom ≫ (moduleCechComplexOfFamily paired).map η := by
  let H := alternatingCofaceMapComplex (ModuleCat.{u} R)
  change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
  rw [← H.map_comp, ← H.map_comp]
  apply congrArg H.map
  exact Cech.productCosimplicialDiagonalIso_natural A B η

/-- The Alexander–Whitney comparison on the product cover, natural in
the coefficient presheaf and with the actual paired Čech complex as target. -/
def biCechToPaired : biCechTotalComplex (R := R) A B ⟶ moduleCechComplexOfFamily paired where
  app F := Bicosimplicial.alexanderWhitney (Cech.productCosimplicial A B F) ≫
    (pairedDiagonalIso A B F).hom
  naturality {F G} η := by
    change Bicosimplicial.totalComplexMap (Cech.productCosimplicialMap A B η) ≫ _ = _
    rw [← Category.assoc, Bicosimplicial.alexanderWhitney_naturality,
      Category.assoc, pairedDiagonalIso_natural, ← Category.assoc]

/-- On each Čech bidegree the comparison restricts along the front and
back faces and then identifies the diagonal with the paired family. -/
@[reassoc]
lemma ιTotal_biCechToPaired (F : Presheaf (R := R) (P := P))
    (p q k : ℕ) (h : p + q = k) :
    (Bicosimplicial.bicomplex (Cech.productCosimplicial A B F)).ιTotal (ComplexShape.up ℕ) p q k h ≫
        ((biCechToPaired A B).app F).f k =
      Bicosimplicial.awComponent (Cech.productCosimplicial A B F) p q k h ≫
        (Cech.pairedCochainsEquiv A B F k).toModuleIso.hom := by
  change _ ≫ (Bicosimplicial.alexanderWhitney (Cech.productCosimplicial A B F)).f k ≫
      (pairedDiagonalIso A B F).hom.f k = _
  rw [Bicosimplicial.ιTotal_alexanderWhitney_f_assoc]
  rfl

variable (f : P ⟶ Spec (CommRingCat.of R))

/-- The totalization of the independent Čech directions and exterior
form degrees on a pair of open families. -/
def biCechExteriorBicomplex :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  HomologicalComplex₂.flip (((biCechTotalComplex A B).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (exteriorPresheafComplex f))

/-- The comparison of the de Rham totalizations, with Alexander–Whitney
in each form degree. -/
def biCechExteriorToPaired :
    HomologicalComplex₂.total (biCechExteriorBicomplex A B f) (ComplexShape.up ℕ) ⟶
      HomologicalComplex₂.total (exteriorCechBicomplexOfFamily f paired) (ComplexShape.up ℕ) :=
  (HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up ℕ)).map
    ((HomologicalComplex₂.flipFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map
      ((NatTrans.mapHomologicalComplex (biCechToPaired A B) (ComplexShape.up ℕ)).app
        (exteriorPresheafComplex f)))

/-- The exterior total comparison applies the Čech comparison at every
included form degree. -/
@[reassoc]
lemma ιTotal_biCechExteriorToPaired (k m n : ℕ) (h : k + m = n) :
    (biCechExteriorBicomplex A B f).ιTotal (ComplexShape.up ℕ) k m n h ≫
        (biCechExteriorToPaired A B f).f n =
      ((biCechToPaired A B).app (exteriorForms f m)).f k ≫
        (exteriorCechBicomplexOfFamily f paired).ιTotal (ComplexShape.up ℕ) k m n h := by
  let ψ : biCechExteriorBicomplex A B f ⟶ exteriorCechBicomplexOfFamily f paired :=
    (HomologicalComplex₂.flipFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map
      ((NatTrans.mapHomologicalComplex (biCechToPaired A B) (ComplexShape.up ℕ)).app
        (exteriorPresheafComplex f))
  exact HomologicalComplex₂.ιTotal_map _ _ ψ (ComplexShape.up ℕ) k m n h

end Presheaves

section AffineProduct

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  (f : P ⟶ Spec (CommRingCat.of R))


/-- The totalized comparison landing on the actual affine open cover
of the fibre product. -/
def biCechExteriorToAffineProduct :
    HomologicalComplex₂.total
        (biCechExteriorBicomplex (coverPreimages p₁ U) (coverPreimages p₂ V) f)
        (ComplexShape.up ℕ) ⟶
      exteriorCechTotal f (productAffineCover hP U V) :=
  biCechExteriorToPaired (coverPreimages p₁ U) (coverPreimages p₂ V) f ≫
    eqToHom (congrArg (fun W => HomologicalComplex₂.total (exteriorCechBicomplexOfFamily f W)
      (ComplexShape.up ℕ)) (funext fun ij => (coverOpens_productAffineCover hP U V ij).symm))

end AffineProduct

end Langlands.AlgebraicGeometry.AffineCechDeRham
