import Langlands.AlgebraicGeometry.AffineDeRhamProductTotalTerms
import Langlands.Cohomology.ModuleComplex.TensorTotalCochainDifferential

/-! # The front and back restrictions in the de Rham product comparison -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HomologicalComplex Opposite TopologicalSpace
open Langlands.Cohomology Langlands.Cohomology.ModuleComplex
open Langlands.AlgebraicGeometry.Picard.FieldTwoAxisH1Injectivity (prodOpen)
open Langlands.Algebra
open scoped TensorProduct Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms

local notation "up" => ComplexShape.up ℕ

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀]


private abbrev pairedFamily {I J : Type u} (A : I → P.Opens) (B : J → P.Opens) : I × J → P.Opens :=
  fun ij => A ij.1 ⊓ B ij.2

local notation "U₁" => coverPreimages p₁ U
local notation "V₂" => coverPreimages p₂ V
local notation "W" => pairedFamily (U₁) (V₂)
local notation "B" => biCechExteriorBicomplex (U₁) (V₂) πP
local notation "K" => exteriorCechBicomplex πX U
local notation "L" => exteriorCechBicomplex πY V
local notation "P₀" => exteriorCechBicomplexOfFamily πP (W)
local notation "ProdForms" => exteriorForms πP

private abbrev frontFace (p q : ℕ) : ⦋p⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.subinterval 0 p (by omega)

private abbrev backFace (p q : ℕ) : ⦋q⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.subinterval p q (by omega)

private lemma pairedAlexanderWhitney_apply {I J : Type u}
    (C : I → P.Opens) (D : J → P.Opens) (F : (Opens P)ᵒᵖ ⥤ ModuleCat.{u} R)
    (p q : ℕ) (z : Cech.BiModuleCochains C D F p q) (σ : Fin (p + q + 1) → I × J) :
    Cech.pairedCochainsEquiv C D F (p + q)
        (Bicosimplicial.awComponent (Cech.productCosimplicial C D F) p q (p + q) rfl z) σ =
      Cech.restrictModule F ((Cech.productInter_diagonal C D σ).ge.trans
        (inf_le_inf (Cech.inter_le_comp (U := C) (Prod.fst ∘ σ) (frontFace p q).toOrderHom)
          (Cech.inter_le_comp (U := D) (Prod.snd ∘ σ) (backFace p q).toOrderHom)))
        (z ((Prod.fst ∘ σ) ∘ (frontFace p q).toOrderHom)
          ((Prod.snd ∘ σ) ∘ (backFace p q).toOrderHom)) :=
  Cech.restrictModule_restrictModule F _ _ _

/-- Indices of the first projection on the front face of a product tuple. -/
abbrev frontTuple {p q : ℕ} (σ : Fin (p + q + 1) → U.I₀ × V.I₀) :
    Fin (p + 1) → U.I₀ :=
  (Prod.fst ∘ σ) ∘ (frontFace p q).toOrderHom

/-- Indices of the second projection on the back face of a product tuple. -/
abbrev backTuple {p q : ℕ} (σ : Fin (p + q + 1) → U.I₀ × V.I₀) :
    Fin (q + 1) → V.I₀ :=
  (Prod.snd ∘ σ) ∘ (backFace p q).toOrderHom

omit [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀] in
private lemma paired_le_productFaces (p q : ℕ) (σ : Fin (p + q + 1) → U.I₀ × V.I₀) :
    Cech.inter (W) σ ≤ prodOpen p₁ p₂
      (Cech.inter (coverOpens U) (frontTuple U V σ))
      (Cech.inter (coverOpens V) (backTuple U V σ)) :=
  (Cech.productInter_diagonal (U₁) (V₂) σ).ge.trans
    ((inf_le_inf (Cech.inter_le_comp (U := U₁) (Prod.fst ∘ σ) (frontFace p q).toOrderHom)
      (Cech.inter_le_comp (U := V₂) (Prod.snd ∘ σ) (backFace p q).toOrderHom)).trans
       (productInter_eq_prodOpen p₁ p₂ U V (frontTuple U V σ) (backTuple U V σ)).le)

omit [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀] in
private lemma ιBiCechExterior_toPaired (p q m n : ℕ) (h : p + q + m = n) :
    ιBiCechExterior p₁ p₂ πP U V p q m n h ≫ (biCechExteriorToPaired (U₁) (V₂) πP).f n =
      Bicosimplicial.awComponent (Cech.productCosimplicial (U₁) (V₂) ((ProdForms) m)) p q
          (p + q) rfl ≫
        (Cech.pairedCochainsEquiv (U₁) (V₂) ((ProdForms) m) (p + q)).toModuleIso.hom ≫
        (P₀).ιTotal up (p + q) m n h := by
  let C := Bicosimplicial.bicomplex (Cech.productCosimplicial (U₁) (V₂) ((ProdForms) m))
  change (C.ιTotal up p q (p + q) rfl ≫ (B).ιTotal up (p + q) m n h) ≫ _ = _
  rw [Category.assoc, ιTotal_biCechExteriorToPaired, ιTotal_biCechToPaired_assoc]

/-- Send tensor cochains to the total complex on the family of paired opens. -/
def productTensorToPaired (n : ℕ) :
    (tensorOfTotals K L).X n →ₗ[R] ((P₀).total up).X n :=
  ((biCechExteriorToPaired (U₁) (V₂) πP).f n).hom.comp
    (productTensorCochainEquiv hπ hP U V n).toLinearMap

/-- Send tensor cochains to the paired total complex and then along a
morphism of cochain complexes. -/
def productTensorToPairedThen {A : CochainComplex (ModuleCat.{u} R) ℕ}
    (ψ : (P₀).total up ⟶ A) (n : ℕ) : (tensorOfTotals K L).X n →ₗ[R] A.X n :=
  (ψ.f n).hom.comp (productTensorToPaired hπ hP U V n)

private lemma comp_f_apply {A₁ A₂ A₃ : CochainComplex (ModuleCat.{u} R) ℕ}
    (φ : A₁ ⟶ A₂) (ψ : A₂ ⟶ A₃) (n : ℕ) (x : A₁.X n) :
    (φ ≫ ψ).f n x = ψ.f n (φ.f n x) := by
  rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply]

/-- The composite is the regrouping equivalence followed by the composed
morphism of total complexes. -/
lemma productTensorToPairedThen_apply {A : CochainComplex (ModuleCat.{u} R) ℕ}
    (ψ : (P₀).total up ⟶ A) (n : ℕ) (x : (tensorOfTotals K L).X n) :
    productTensorToPairedThen hπ hP U V ψ n x =
      (biCechExteriorToPaired (U₁) (V₂) πP ≫ ψ).f n
        (productTensorCochainEquiv hπ hP U V n x) :=
  (comp_f_apply (biCechExteriorToPaired (U₁) (V₂) πP) ψ n
    (productTensorCochainEquiv hπ hP U V n x)).symm

/-- The product in an included bidegree is restricted to the front face
in the first cover and the back face in the second cover. -/
lemma productTensorToPaired_ι_tmul (p q a b n : ℕ) (h : p + a + (q + b) = n)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q) :
    productTensorToPaired hπ hP U V n (tensorTotalInclusion K L p q a b n h x y) =
      (-1 : R) ^ (a * q) • ((P₀).ιTotal up (p + q) (a + b) n (by
        change p + q + (a + b) = n
        omega))
        (Cech.pairedCochainsEquiv (U₁) (V₂) ((ProdForms) (a + b)) (p + q)
          (Bicosimplicial.awComponent (Cech.productCosimplicial (U₁) (V₂) ((ProdForms) (a + b)))
            p q (p + q) rfl (exteriorBiCochainProduct hπ hP U V p q a b (x ⊗ₜ[R] y)))) := by
  change ((biCechExteriorToPaired (U₁) (V₂) πP).f n).hom
    (productTensorCochainEquiv hπ hP U V n (tensorTotalInclusion K L p q a b n h x y)) = _
  rw [show productTensorCochainEquiv hπ hP U V n (tensorTotalInclusion K L p q a b n h x y) = _ from
    productTensorCochainEquiv_ι_tmul hπ hP U V p q a b n h x y, map_smul]
  exact congrArg ((-1 : R) ^ (a * q) • ·)
    (ConcreteCategory.congr_hom (ιBiCechExterior_toPaired (p₁ := p₁) (p₂ := p₂)
      (πP := πP) U V p q (a + b) n (by omega))
      (exteriorBiCochainProduct hπ hP U V p q a b (x ⊗ₜ[R] y)))

/-- The front and back exterior product cochain in a fixed pair of
Čech and form degrees. -/
abbrev pairedExteriorProductCochain (p q a b : ℕ)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q) :
    Cech.ModuleCochains (W) ((ProdForms) (a + b)) (p + q) :=
  Cech.pairedCochainsEquiv (U₁) (V₂) ((ProdForms) (a + b)) (p + q)
    (Bicosimplicial.awComponent (Cech.productCosimplicial (U₁) (V₂) ((ProdForms) (a + b)))
      p q (p + q) rfl (exteriorBiCochainProduct hπ hP U V p q a b (x ⊗ₜ[R] y)))

omit [Finite U.I₀] [Finite V.I₀] in
/-- On every tuple of paired opens the cochain is the ordered exterior
product of forms pulled from the two indicated subtuples. -/
lemma coe_pairedExteriorProductCochain (p q a b : ℕ)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q)
    (σ : Fin (p + q + 1) → U.I₀ × V.I₀) :
    let A := (sectionAlgebras πP).obj (op (Cech.inter (W) σ))
    let e := paired_le_productFaces (p₁ := p₁) (p₂ := p₂) U V p q σ
    (show ExteriorForms R A (a + b) from pairedExteriorProductCochain hπ hP U V p q a b x y σ).val =
      (mapExterior (sectionAlgHomOver p₁ hπ (e.trans inf_le_left)) a (x (frontTuple U V σ)) :
        ExteriorAlgebra A Ω[A⁄R]) *
      (mapExterior (sectionAlgHomOver p₂ (hP.w.symm.trans hπ) (e.trans inf_le_right))
        b (y (backTuple U V σ)) : ExteriorAlgebra A Ω[A⁄R]) := by
  let F := (ProdForms) (a + b)
  let s := frontTuple U V σ
  let t := backTuple U V σ
  let e := paired_le_productFaces (p₁ := p₁) (p₂ := p₂) U V p q σ
  let T := exteriorSectionProduct hπ hP (Cech.inter (coverOpens U) s) (Cech.inter (coverOpens V) t)
    (isAffineOpen_inter πX U s) (isAffineOpen_inter πY V t) a b (x s ⊗ₜ[R] y t)
  have h : pairedExteriorProductCochain hπ hP U V p q a b x y σ =
      Cech.restrictModule F e T := by
    unfold pairedExteriorProductCochain
    rw [pairedAlexanderWhitney_apply, exteriorBiCochainProduct_tmul,
      Cech.restrictModule_restrictModule]
  rw [h]
  exact coe_restrict_exteriorSectionProduct hπ hP _ _
    (isAffineOpen_inter πX U s) (isAffineOpen_inter πY V t) e a b (x s) (y t)

private lemma eqToHom_family_apply {I : Type u} {C D : I → P.Opens} (e : C = D)
    (k m : ℕ) (z : Cech.ModuleCochains C (exteriorForms πP m) k) (σ : Fin (k + 1) → I) :
    (eqToHom (congrArg (fun H => ((exteriorCechBicomplexOfFamily πP H).X k).X m) e)) z σ =
      Cech.restrictModule (exteriorForms πP m)
        (le_of_eq (congrArg (fun H => Cech.inter H σ) e).symm) (z σ) := by
  subst D
  rw [eqToHom_refl]
  exact (Cech.restrictModule_self _ _ _).symm

local notation "Uprod" => productAffineCover hP U V
local notation "Kprod" => exteriorCechBicomplex πP (Uprod)

omit [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀] in
private lemma pairedFamilyEq : (W) = coverOpens (Uprod) :=
  funext fun ij => (coverOpens_productAffineCover hP U V ij).symm

section Transport

variable {D : U.I₀ × V.I₀ → P.Opens}

/-- Transport of the total complex of paired opens along an equality of
open families. -/
def pairedTotalTransport (e : (W) = D) :
    (P₀).total up ⟶ (exteriorCechBicomplexOfFamily πP D).total up :=
  eqToHom (congrArg (fun H => (exteriorCechBicomplexOfFamily πP H).total up) e)

include hπ hP in
/-- Transport the product cochain to an equal family of opens. -/
def exteriorProductCochainToFamily (e : (W) = D) (p q a b : ℕ)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q) :
    Cech.ModuleCochains D (exteriorForms πP (a + b)) (p + q) :=
  (eqToHom (congrArg (fun H => ((exteriorCechBicomplexOfFamily πP H).X (p + q)).X (a + b)) e))
    (pairedExteriorProductCochain hπ hP U V p q a b x y)

include hπ hP in
/-- The tensor product comparison transported to an equal family. -/
def productTensorToCoverFamily (e : (W) = D) (n : ℕ) :
    (tensorOfTotals K L).X n →ₗ[R] ((exteriorCechBicomplexOfFamily πP D).total up).X n :=
  productTensorToPairedThen hπ hP U V (pairedTotalTransport (πP := πP) U V e) n

set_option maxHeartbeats 200000 in
/-- Transport preserves the front and back formula on an included product. -/
lemma productTensorToCoverFamily_ι_tmul (e : (W) = D) (p q a b n : ℕ) (h : p + a + (q + b) = n)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q) :
    productTensorToCoverFamily hπ hP U V e n (tensorTotalInclusion K L p q a b n h x y) =
      (-1 : R) ^ (a * q) •
        (exteriorCechBicomplexOfFamily πP D).ιTotal up (p + q) (a + b) n (by
          change p + q + (a + b) = n
          omega)
        (exteriorProductCochainToFamily hπ hP U V e p q a b x y) := by
  subst D
  exact productTensorToPaired_ι_tmul hπ hP U V p q a b n h x y

omit [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀] in
private lemma tuple_le_productFaces_of_familyEq (e : (W) = D)
    (p q : ℕ) (σ : Fin (p + q + 1) → U.I₀ × V.I₀) :
    Cech.inter D σ ≤ prodOpen p₁ p₂
      (Cech.inter (coverOpens U) (frontTuple U V σ))
      (Cech.inter (coverOpens V) (backTuple U V σ)) :=
  (le_of_eq (congrArg (fun F => Cech.inter F σ) e).symm).trans
    (paired_le_productFaces U V p q σ)

omit [Finite U.I₀] [Finite V.I₀] in
private lemma coe_exteriorProductCochainToFamily (e : (W) = D) (p q a b : ℕ)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q)
    (σ : Fin (p + q + 1) → U.I₀ × V.I₀) :
    let A := (sectionAlgebras πP).obj (op (Cech.inter D σ))
    let h := tuple_le_productFaces_of_familyEq U V e p q σ
    (show ExteriorForms R A (a + b) from exteriorProductCochainToFamily hπ hP U V e p q a b x y σ).val =
      (mapExterior (sectionAlgHomOver p₁ hπ (h.trans inf_le_left)) a (x (frontTuple U V σ)) :
        ExteriorAlgebra A Ω[A⁄R]) *
      (mapExterior (sectionAlgHomOver p₂ (hP.w.symm.trans hπ) (h.trans inf_le_right))
        b (y (backTuple U V σ)) : ExteriorAlgebra A Ω[A⁄R]) := by
  subst D
  exact coe_pairedExteriorProductCochain hπ hP U V p q a b x y σ

end Transport

/-- The front and back product cochain on the actual affine product cover. -/
abbrev affineProductExteriorCochain (p q a b : ℕ)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q) :
    Cochains (Uprod) (exteriorForms πP (a + b)) (p + q) :=
  exteriorProductCochainToFamily hπ hP U V (pairedFamilyEq hP U V) p q a b x y

omit [Finite U.I₀] [Finite V.I₀] in
lemma affineProductExteriorCochain_apply (p q a b : ℕ)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q)
    (σ : Fin (p + q + 1) → (Uprod).I₀) :
    affineProductExteriorCochain hπ hP U V p q a b x y σ =
      Cech.restrictModule (exteriorForms πP (a + b))
        (le_of_eq (congrArg (fun H => Cech.inter H σ) (pairedFamilyEq hP U V)).symm)
        (pairedExteriorProductCochain hπ hP U V p q a b x y σ) :=
  eqToHom_family_apply (πP := πP) (pairedFamilyEq hP U V) (p + q) (a + b) _ σ

/-- The tensor comparison followed by Alexander–Whitney as a linear
map to the total cochains of the actual affine product cover. -/
abbrev productTensorToAffineCover (n : ℕ) :
    (tensorOfTotals K L).X n →ₗ[R] ((Kprod).total up).X n :=
  productTensorToCoverFamily hπ hP U V (pairedFamilyEq hP U V) n

omit [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀] in
private lemma biCechExteriorToAffineProduct_eq :
    biCechExteriorToAffineProduct hP U V πP =
      biCechExteriorToPaired (U₁) (V₂) πP ≫
        pairedTotalTransport (πP := πP) U V (pairedFamilyEq hP U V) :=
  rfl

set_option maxHeartbeats 200000 in
/-- The signed front and back formula on the actual affine product cover. -/
lemma productTensorToAffineCover_ι_tmul (p q a b n : ℕ) (h : p + a + (q + b) = n)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q) :
    productTensorToAffineCover hπ hP U V n (tensorTotalInclusion K L p q a b n h x y) =
      (-1 : R) ^ (a * q) • (Kprod).ιTotal up (p + q) (a + b) n (by
        change p + q + (a + b) = n
        omega) (affineProductExteriorCochain hπ hP U V p q a b x y) :=
  productTensorToCoverFamily_ι_tmul hπ hP U V (pairedFamilyEq hP U V) p q a b n h x y

omit [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀] in
/-- The tuple intersection of the product cover is contained in the product
of the first front and second back intersections. -/
lemma productCoverTuple_le_productFaces (p q : ℕ) (σ : Fin (p + q + 1) → (Uprod).I₀) :
    Cech.inter (coverOpens (Uprod)) σ ≤ prodOpen p₁ p₂
      (Cech.inter (coverOpens U) (frontTuple U V σ))
      (Cech.inter (coverOpens V) (backTuple U V σ)) :=
  tuple_le_productFaces_of_familyEq U V (pairedFamilyEq hP U V) p q σ

omit [Finite U.I₀] [Finite V.I₀] in
/-- The front and back cup cochain multiplies the two projection pullbacks
on each intersection of the actual product cover. -/
lemma coe_affineProductExteriorCochain (p q a b : ℕ)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q)
    (σ : Fin (p + q + 1) → (Uprod).I₀) :
    let A := (sectionAlgebras πP).obj (op (Cech.inter (coverOpens (Uprod)) σ))
    let h := productCoverTuple_le_productFaces hP U V p q σ
    (show ExteriorForms R A (a + b) from affineProductExteriorCochain hπ hP U V p q a b x y σ).val =
      (mapExterior (sectionAlgHomOver p₁ hπ (h.trans inf_le_left)) a (x (frontTuple U V σ)) :
        ExteriorAlgebra A Ω[A⁄R]) *
      (mapExterior (sectionAlgHomOver p₂ (hP.w.symm.trans hπ) (h.trans inf_le_right))
        b (y (backTuple U V σ)) : ExteriorAlgebra A Ω[A⁄R]) :=
  coe_exteriorProductCochainToFamily hπ hP U V (pairedFamilyEq hP U V) p q a b x y σ

section Apply

variable {D : U.I₀ × V.I₀ → P.Opens}

private lemma productTensorToCoverFamily_eq (e : (W) = D) (n : ℕ) :
    productTensorToCoverFamily hπ hP U V e n =
      productTensorToPairedThen hπ hP U V (pairedTotalTransport (πP := πP) U V e) n :=
  rfl

private lemma productTensorToCoverFamily_apply_aux (e : (W) = D) (n : ℕ)
    (x : (tensorOfTotals K L).X n) :
    productTensorToPairedThen hπ hP U V (pairedTotalTransport (πP := πP) U V e) n x =
      (biCechExteriorToPaired (U₁) (V₂) πP ≫ pairedTotalTransport (πP := πP) U V e).f n
        (productTensorCochainEquiv hπ hP U V n x) :=
  productTensorToPairedThen_apply hπ hP U V (pairedTotalTransport (πP := πP) U V e) n x

/-- The transported comparison is the regrouping equivalence followed by
the paired comparison and the transport of total complexes. -/
lemma productTensorToCoverFamily_apply (e : (W) = D) (n : ℕ) (x : (tensorOfTotals K L).X n) :
    productTensorToCoverFamily hπ hP U V e n x =
      (biCechExteriorToPaired (U₁) (V₂) πP ≫ pairedTotalTransport (πP := πP) U V e).f n
        (productTensorCochainEquiv hπ hP U V n x) :=
  (DFunLike.congr_fun (productTensorToCoverFamily_eq hπ hP U V e n) x).trans
    (productTensorToCoverFamily_apply_aux hπ hP U V e n x)

end Apply

/-- On the actual affine product cover the linear comparison is the
regrouping equivalence followed by the totalized Alexander–Whitney
comparison. -/
lemma productTensorToAffineCover_apply (n : ℕ) (x : (tensorOfTotals K L).X n) :
    productTensorToAffineCover hπ hP U V n x =
      (biCechExteriorToAffineProduct hP U V πP).f n
        (productTensorCochainEquiv hπ hP U V n x) :=
  (productTensorToCoverFamily_apply hπ hP U V (pairedFamilyEq hP U V) n x).trans
    (congrArg (fun φ => φ.f n (productTensorCochainEquiv hπ hP U V n x))
      (biCechExteriorToAffineProduct_eq hP U V).symm)

end Langlands.AlgebraicGeometry.AffineCechDeRham
