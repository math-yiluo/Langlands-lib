import Langlands.AlgebraicGeometry.AffineDeRhamProductTotalTerms

/-! # The differentials in the iterated product total -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Prod Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicTopology Langlands.Cohomology Langlands.Cohomology.ModuleComplex
open scoped Simplicial TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024
set_option maxHeartbeats 900000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

local notation "up" => ComplexShape.up ℕ

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)


local notation "U₁" => coverPreimages p₁ U
local notation "V₂" => coverPreimages p₂ V
local notation "B" => biCechExteriorBicomplex U₁ V₂ πP

variable (p₁ p₂ πP) in
/-- The product Čech bicomplex at one exterior form degree. -/
abbrev productCechForms (m : ℕ) :=
  Bicosimplicial.bicomplex (Cech.productCosimplicial U₁ V₂ (exteriorForms πP m))

local notation "C" => productCechForms p₁ p₂ πP U V

variable (p₁ p₂ πP) in
/-- The exterior differential on the product Čech bicomplex. -/
abbrev productCechFormsDifferential (m : ℕ) (hm : m ≤ 2) : C m ⟶ C (m + 1) :=
  Bicosimplicial.bicomplexMap (Cech.productCosimplicialMap U₁ V₂ (exteriorDifferential πP m hm))

local notation "dForm" => productCechFormsDifferential p₁ p₂ πP U V

private lemma sum_zsmul_apply {M N : ModuleCat.{u} R} {ι : Type*} [Fintype ι]
    (c : ι → ℤ) (f : ι → (M ⟶ N)) (x : M) :
    (∑ i, c i • f i) x = ∑ i, c i • f i x := by
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]

private lemma tensor_sum_left {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P] {ι : Type*} [Fintype ι]
    (F : M ⊗[R] N →ₗ[R] P) (c : ι → ℤ) (f : ι → M) (y : N) :
    F ((∑ i, c i • f i) ⊗ₜ[R] y) = ∑ i, c i • F (f i ⊗ₜ[R] y) := by
  rw [TensorProduct.sum_tmul, map_sum]
  simp only [← TensorProduct.smul_tmul', map_zsmul]

private lemma tensor_sum_right {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P] {ι : Type*} [Fintype ι]
    (F : M ⊗[R] N →ₗ[R] P) (c : ι → ℤ) (x : M) (f : ι → N) :
    F (x ⊗ₜ[R] (∑ i, c i • f i)) = ∑ i, c i • F (x ⊗ₜ[R] f i) := by
  rw [TensorProduct.tmul_sum, map_sum]
  simp only [TensorProduct.tmul_smul, map_zsmul]

private lemma cosimplicial_d_sum (F : CosimplicialObject (ModuleCat.{u} R))
    (p : ℕ) (x : F.obj ⦋p⦌) :
    ((alternatingCofaceMapComplex _).obj F).d p (p + 1) x =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • F.map (SimplexCategory.δ i) x := by
  have h := CochainComplex.of_d (fun q => F.obj ⦋q⦌) (AlternatingCofaceMapComplex.objD F) p
  exact (ConcreteCategory.congr_hom h x).trans
    (sum_zsmul_apply (fun i : Fin (p + 2) => (-1 : ℤ) ^ (i : ℕ))
      (fun i => F.map (SimplexCategory.δ i)) x)

section Cofaces

variable (F : SimplexCategory × SimplexCategory ⥤ ModuleCat.{u} R)
  (A D : CosimplicialObject (ModuleCat.{u} R))
  (G : ∀ i j, A.obj i ⊗[R] D.obj j →ₗ[R] F.obj (i, j))
  (hG : ∀ {i j : SimplexCategory × SimplexCategory} (θ : i ⟶ j)
    (x : A.obj i.1) (y : D.obj i.2),
    F.map θ (G i.1 i.2 (x ⊗ₜ[R] y)) = G j.1 j.2 (A.map θ.1 x ⊗ₜ[R] D.map θ.2 y))

include hG in
private lemma bicomplex_d_tmul_left (p q : ℕ) (x : A.obj ⦋p⦌) (y : D.obj ⦋q⦌)
    (x' : A.obj ⦋p + 1⦌) (hx : ((alternatingCofaceMapComplex _).obj A).d p (p + 1) x = x') :
    ((Bicosimplicial.bicomplex F).d p (p + 1)).f q (G ⦋p⦌ ⦋q⦌ (x ⊗ₜ[R] y)) =
      G ⦋p + 1⦌ ⦋q⦌ (x' ⊗ₜ[R] y) := by
  rw [← hx, Bicosimplicial.bicomplex_d_f, sum_zsmul_apply, cosimplicial_d_sum, tensor_sum_left]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun t => (-1 : ℤ) ^ (i : ℕ) • t) ?_
  refine (hG (SimplexCategory.δ i ×ₘ 𝟙 ⦋q⦌) x y).trans ?_
  change G ⦋p + 1⦌ ⦋q⦌ (A.map (SimplexCategory.δ i) x ⊗ₜ[R] D.map (𝟙 ⦋q⦌) y) = _
  rw [D.map_id, ConcreteCategory.id_apply]

include hG in
private lemma bicomplex_d_tmul_right (p q : ℕ) (x : A.obj ⦋p⦌) (y : D.obj ⦋q⦌)
    (y' : D.obj ⦋q + 1⦌) (hy : ((alternatingCofaceMapComplex _).obj D).d q (q + 1) y = y') :
    ((Bicosimplicial.bicomplex F).X p).d q (q + 1) (G ⦋p⦌ ⦋q⦌ (x ⊗ₜ[R] y)) =
      G ⦋p⦌ ⦋q + 1⦌ (x ⊗ₜ[R] y') := by
  rw [← hy, Bicosimplicial.bicomplex_X_d, sum_zsmul_apply, cosimplicial_d_sum, tensor_sum_right]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun t => (-1 : ℤ) ^ (i : ℕ) • t) ?_
  refine (hG (𝟙 ⦋p⦌ ×ₘ SimplexCategory.δ i) x y).trans ?_
  change G ⦋p⦌ ⦋q + 1⦌ (A.map (𝟙 ⦋p⦌) x ⊗ₜ[R] D.map (SimplexCategory.δ i) y) = _
  rw [A.map_id, ConcreteCategory.id_apply]

end Cofaces

variable [IsSeparated πX] [IsSeparated πY]

private abbrev productCosimplicialForms (m : ℕ) := Cech.productCosimplicial U₁ V₂ (exteriorForms πP m)
private abbrev leftCosimplicialForms (a : ℕ) := Cech.moduleCosimplicial (coverOpens U) (exteriorForms πX a)
private abbrev rightCosimplicialForms (b : ℕ) := Cech.moduleCosimplicial (coverOpens V) (exteriorForms πY b)

local notation "F" => productCosimplicialForms (p₁ := p₁) (p₂ := p₂) (πP := πP) U V
local notation "A" => leftCosimplicialForms (πX := πX) U
local notation "D" => rightCosimplicialForms (πY := πY) V

/-- Exterior product on the terms of the two cosimplicial objects. -/
abbrev cosimplicialExteriorProduct (a b : ℕ) (i j : SimplexCategory) :
    (A a).obj i ⊗[R] (D b).obj j →ₗ[R] (F (a + b)).obj (i, j) :=
  exteriorBiCochainProduct hπ hP U V i.len j.len a b

private lemma termProduct_natural (a b : ℕ) {i j : SimplexCategory × SimplexCategory} (θ : i ⟶ j)
    (x : (A a).obj i.1) (y : (D b).obj i.2) :
    (F (a + b)).map θ (cosimplicialExteriorProduct hπ hP U V a b i.1 i.2 (x ⊗ₜ[R] y)) =
      cosimplicialExteriorProduct hπ hP U V a b j.1 j.2 ((A a).map θ.1 x ⊗ₜ[R] (D b).map θ.2 y) :=
  exteriorBiCochainProduct_restrict hπ hP U V θ a b x y

/-- The first Čech differential on a product cochain is induced from
the first factor. -/
lemma productCechForms_d_left (p q a b : ℕ)
    (x : (A a).obj ⦋p⦌) (y : (D b).obj ⦋q⦌) :
    ((C (a + b)).d p (p + 1)).f q
        (cosimplicialExteriorProduct hπ hP U V a b ⦋p⦌ ⦋q⦌ (x ⊗ₜ[R] y)) =
      cosimplicialExteriorProduct hπ hP U V a b ⦋p + 1⦌ ⦋q⦌
        (((moduleCechComplex U).obj (exteriorForms πX a)).d p (p + 1) x ⊗ₜ[R] y) :=
  bicomplex_d_tmul_left (F (a + b)) (A a) (D b) (cosimplicialExteriorProduct hπ hP U V a b)
    (termProduct_natural hπ hP U V a b) p q x y _ rfl

/-- The second Čech differential on a product cochain is induced from
the second factor. -/
lemma productCechForms_d_right (p q a b : ℕ)
    (x : (A a).obj ⦋p⦌) (y : (D b).obj ⦋q⦌) :
    ((C (a + b)).X p).d q (q + 1)
        (cosimplicialExteriorProduct hπ hP U V a b ⦋p⦌ ⦋q⦌ (x ⊗ₜ[R] y)) =
      cosimplicialExteriorProduct hπ hP U V a b ⦋p⦌ ⦋q + 1⦌
        (x ⊗ₜ[R] ((moduleCechComplex V).obj (exteriorForms πY b)).d q (q + 1) y) :=
  bicomplex_d_tmul_right (F (a + b)) (A a) (D b) (cosimplicialExteriorProduct hπ hP U V a b)
    (termProduct_natural hπ hP U V a b) p q x y _ rfl

variable (p₁ p₂ πP) in
/-- Transport the product Čech cochains along an equality of form degrees. -/
def productCechFormDegreeEquiv (p q : ℕ) {m m' : ℕ} (h : m = m') :
    ((C m).X p).X q ≃ₗ[R] ((C m').X p).X q := by
  subst m'
  exact LinearEquiv.refl _ _

private lemma productCechFormDegreeEquiv_apply (p q : ℕ) {m m' : ℕ} (h : m = m')
    (z : ((C m).X p).X q) (s : Fin (p + 1) → U.I₀) (t : Fin (q + 1) → V.I₀) :
    productCechFormDegreeEquiv p₁ p₂ πP U V p q h z s t =
      RelativeForms.exteriorDegreeEquiv R
        ((sectionAlgebras πP).obj (op (Cech.productInter U₁ V₂ s t))) h (z s t) := by
  subst m'
  rfl

/-- The exterior differential on the product of tuple cochains is the
signed sum of the exterior differentials of the two factors. -/
lemma productCechForms_d_form (p q a b : ℕ) (hm : a + b ≤ 2)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q) :
    (((dForm (a + b) hm).f p).f q) (exteriorBiCochainProduct hπ hP U V p q a b (x ⊗ₜ[R] y)) =
      productCechFormDegreeEquiv p₁ p₂ πP U V p q (Nat.succ_add a b)
        (exteriorBiCochainProduct hπ hP U V p q (a + 1) b
          (cochainMap U (exteriorDifferential πX a (by omega)) p x ⊗ₜ[R] y)) +
      (-1 : R) ^ a • (show ((C (a + b + 1)).X p).X q from
        exteriorBiCochainProduct hπ hP U V p q a (b + 1)
          (x ⊗ₜ[R] cochainMap V (exteriorDifferential πY b (by omega)) q y)) := by
  funext s t
  change _ =
    productCechFormDegreeEquiv p₁ p₂ πP U V p q (Nat.succ_add a b)
      (exteriorBiCochainProduct hπ hP U V p q (a + 1) b
        (cochainMap U (exteriorDifferential πX a (by omega)) p x ⊗ₜ[R] y)) s t +
    (-1 : R) ^ a • (show (exteriorForms πP (a + b + 1)).obj (op (Cech.productInter U₁ V₂ s t)) from
      exteriorBiCochainProduct hπ hP U V p q a (b + 1)
        (x ⊗ₜ[R] cochainMap V (exteriorDifferential πY b (by omega)) q y) s t)
  rw [productCechFormDegreeEquiv_apply]
  exact exteriorBiCochainProduct_diff hπ hP U V p q a b hm x y s t

omit [IsSeparated πX] [IsSeparated πY] in
lemma ιBiCechExterior_reindex (p q m k n : ℕ) (hk : p + q = k) (hn : k + m = n)
    (z : ((C m).X p).X q) :
    (B).ιTotal up k m n hn ((C m).ιTotal up p q k hk z) =
      ιBiCechExterior p₁ p₂ πP U V p q m n (by omega) z := by
  subst k
  rfl

omit [IsSeparated πX] [IsSeparated πY] in
lemma ιBiCechExterior_formDegree (p q n : ℕ) {m m' : ℕ} (hm : m = m') (h : p + q + m = n)
    (z : ((C m).X p).X q) :
    ιBiCechExterior p₁ p₂ πP U V p q m' n (by omega)
        (productCechFormDegreeEquiv p₁ p₂ πP U V p q hm z) =
      ιBiCechExterior p₁ p₂ πP U V p q m n h z := by
  subst m'
  rfl

omit [IsSeparated πX] [IsSeparated πY] in
/-- The differential of the iterated total on an included product
cochain consists of both Čech differentials and the exterior differential. -/
lemma ιBiCechExterior_d (p q m n : ℕ) (h : p + q + m = n) (hm : m ≤ 2)
    (z : ((C m).X p).X q) :
    ((B).total up).d n (n + 1) (ιBiCechExterior p₁ p₂ πP U V p q m n h z) =
      ιBiCechExterior p₁ p₂ πP U V (p + 1) q m (n + 1) (by omega) (((C m).d p (p + 1)).f q z) +
        (-1 : R) ^ p • ιBiCechExterior p₁ p₂ πP U V p (q + 1) m (n + 1) (by omega)
          (((C m).X p).d q (q + 1) z) +
        (-1 : R) ^ (p + q) • ιBiCechExterior p₁ p₂ πP U V p q (m + 1) (n + 1) (by omega)
          (((dForm m hm).f p).f q z) := by
  change ((B).total up).d n (n + 1) ((B).ιTotal up (p + q) m n h
    ((C m).ιTotal up p q (p + q) rfl z)) = _
  have hout := ConcreteCategory.congr_hom (ιTotal_d_cochain B n ⟨(p + q, m), h⟩)
    ((C m).ιTotal up p q (p + q) rfl z)
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_add, ModuleCat.hom_zsmul,
    LinearMap.add_apply, LinearMap.smul_apply] at hout
  rw [hout]
  have hin := ConcreteCategory.congr_hom
    (ιTotal_d_cochain (C m) (p + q) ⟨(p, q), rfl⟩) z
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_add, ModuleCat.hom_zsmul,
    LinearMap.add_apply, LinearMap.smul_apply] at hin
  have hC : ((B).d (p + q) (p + q + 1)).f m = ((C m).total up).d (p + q) (p + q + 1) := rfl
  have hB : ((B).X (p + q)).d m (m + 1) =
      (HomologicalComplex₂.total.map (dForm m hm) up).f (p + q) := by
    change ((biCechTotalComplex U₁ V₂).map ((exteriorPresheafComplex πP).d m (m + 1))).f
      (p + q) = _
    rw [exteriorPresheafComplex_d _ _ hm]
    rfl
  erw [hC, hin, hB, map_add, map_zsmul]
  erw [← ConcreteCategory.comp_apply ((C m).ιTotal up p q (p + q) rfl),
    HomologicalComplex₂.ιTotal_map, ConcreteCategory.comp_apply]
  rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  erw [ιBiCechExterior_reindex U V (p + 1) q m (p + q + 1) (n + 1)
    (by omega) (by omega),
    ιBiCechExterior_reindex U V p (q + 1) m (p + q + 1) (n + 1)
      (by omega) (by omega),
    ιBiCechExterior_reindex U V p q (m + 1) (p + q) (n + 1)
      rfl (by omega)]

end Langlands.AlgebraicGeometry.AffineCechDeRham
