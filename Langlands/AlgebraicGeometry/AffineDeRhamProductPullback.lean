import Langlands.AlgebraicGeometry.AffineDeRhamProductFrontBack
import Langlands.AlgebraicGeometry.AffineDeRhamTotalPullback
import Langlands.AlgebraicGeometry.AffineDeRhamExteriorAlgebraMap

/-! # Naturality of the de Rham product comparison for product morphisms -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HomologicalComplex Opposite
open Langlands.Cohomology Langlands.Cohomology.ModuleComplex
open Langlands.Algebra
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms

local notation "up" => ComplexShape.up ℕ

section Generic

variable {R : Type u} [CommRing R]
  {K L K' L' : HomologicalComplex₂ (ModuleCat.{u} R) up up} (φ : K ⟶ K') (ψ : L ⟶ L')

/-- The map of tensor complexes induced by two maps of bicomplexes. -/
abbrev tensorOfTotalsMap : tensorOfTotals K L ⟶ tensorOfTotals K' L' :=
  mapBifunctorMap (HomologicalComplex₂.total.map φ up) (HomologicalComplex₂.total.map ψ up)
    (curriedTensor (ModuleCat.{u} R)) up

/-- On an included pure tensor the map applies the two bicomplex maps. -/
lemma tensorOfTotalsMap_tensorTotalInclusion (p q a b n : ℕ) (h : p + a + (q + b) = n)
    (x : (K.X p).X a) (y : (L.X q).X b) :
    ((tensorOfTotalsMap φ ψ).f n).hom (tensorTotalInclusion K L p q a b n h x y) =
      tensorTotalInclusion K' L' p q a b n h (((φ.f p).f a).hom x) (((ψ.f q).f b).hom y) := by
  have h₁ := ConcreteCategory.congr_hom
    (HomologicalComplex.ι_mapBifunctorMap (HomologicalComplex₂.total.map φ up)
      (HomologicalComplex₂.total.map ψ up) (curriedTensor (ModuleCat.{u} R)) up (p + a) (q + b) n h)
    (K.ιTotal up p a (p + a) rfl x ⊗ₜ[R] L.ιTotal up q b (q + b) rfl y)
  have hx := ConcreteCategory.congr_hom
    (HomologicalComplex₂.ιTotal_map _ _ φ up p a (p + a) rfl) x
  have hy := ConcreteCategory.congr_hom
    (HomologicalComplex₂.ιTotal_map _ _ ψ up q b (q + b) rfl) y
  simp only [ConcreteCategory.comp_apply] at h₁ hx hy
  refine h₁.trans ?_
  apply congrArg (ιMapBifunctor (K'.total up) (L'.total up) (curriedTensor (ModuleCat.{u} R)) up
    (p + a) (q + b) n h)
  change (HomologicalComplex₂.total.map φ up).f (p + a) (K.ιTotal up p a (p + a) rfl x) ⊗ₜ[R]
      (HomologicalComplex₂.total.map ψ up).f (q + b) (L.ιTotal up q b (q + b) rfl y) = _
  rw [hx, hy]

end Generic

section Opens

/-- Equal morphisms induce the same algebra map on sections. -/
lemma sectionAlgHomOver_congr {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
    {a b : X ⟶ Y} (hab : a = b) (ha : a ≫ g = f) (hb : b ≫ g = f)
    {V : Y.Opens} {W : X.Opens} (e : W ≤ a ⁻¹ᵁ V) (e' : W ≤ b ⁻¹ᵁ V) :
    sectionAlgHomOver a ha e = sectionAlgHomOver b hb e' := by
  subst hab
  rfl

/-- Two factorizations of the same morphism induce the same composite
algebra map on sections. -/
lemma sectionAlgHomOver_comp_eq_comp {R : Type u} [CommRing R] {X₁ X₂ X₃ X₄ : Scheme.{u}}
    {f₁ : X₁ ⟶ Spec (CommRingCat.of R)} {f₂ : X₂ ⟶ Spec (CommRingCat.of R)}
    {f₃ : X₃ ⟶ Spec (CommRingCat.of R)} {f₄ : X₄ ⟶ Spec (CommRingCat.of R)}
    (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₄) (c : X₁ ⟶ X₃) (d : X₃ ⟶ X₄) (h : a ≫ b = c ≫ d)
    (ha : a ≫ f₂ = f₁) (hb : b ≫ f₄ = f₂) (hc : c ≫ f₃ = f₁) (hd : d ≫ f₄ = f₃)
    {V : X₄.Opens} {W₂ : X₂.Opens} {W₃ : X₃.Opens} {T : X₁.Opens}
    (hbV : W₂ ≤ b ⁻¹ᵁ V) (haW : T ≤ a ⁻¹ᵁ W₂) (hdV : W₃ ≤ d ⁻¹ᵁ V) (hcW : T ≤ c ⁻¹ᵁ W₃) :
    (sectionAlgHomOver a ha haW).comp (sectionAlgHomOver b hb hbV) =
      (sectionAlgHomOver c hc hcW).comp (sectionAlgHomOver d hd hdV) := by
  rw [sectionAlgHomOver_comp, sectionAlgHomOver_comp]
  exact sectionAlgHomOver_congr h _ _ _ _

end Opens

namespace RelativeForms

/-- Two equal composites of algebra maps pull back forms in the same way. -/
lemma mapExterior_comp_eq {R A B B' C : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing B'] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R B'] [Algebra R C]
    (f₁ : A →ₐ[R] B) (g₁ : B →ₐ[R] C) (f₂ : A →ₐ[R] B') (g₂ : B' →ₐ[R] C)
    (h : g₁.comp f₁ = g₂.comp f₂) (n : ℕ) (w : ExteriorForms R A n) :
    mapExterior g₁ n (mapExterior f₁ n w) = mapExterior g₂ n (mapExterior f₂ n w) := by
  have := LinearMap.congr_fun (congrArg (fun F => mapExteriorLinear F n) h) w
  simp only [mapExteriorLinear_comp, LinearMap.comp_apply, mapExteriorLinear_apply] at this
  exact this

end RelativeForms

section Product

variable {R : Type u} [CommRing R] {X Y P X' Y' P' : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  {πX' : X' ⟶ Spec (CommRingCat.of R)} {πY' : Y' ⟶ Spec (CommRingCat.of R)}
  {p₁' : P' ⟶ X'} {p₂' : P' ⟶ Y'} {πP' : P' ⟶ Spec (CommRingCat.of R)}
  (hπ' : p₁' ≫ πX' = πP') (hP' : IsPullback p₁' p₂' πX' πY')
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  (U' : Scheme.AffineOpenCover.{u} X') (V' : Scheme.AffineOpenCover.{u} Y')
  (f : X' ⟶ X) (hf : f ≫ πX = πX') (α : U'.I₀ → U.I₀)
  (hα : ∀ i, coverOpens U' i ≤ f ⁻¹ᵁ coverOpens U (α i))
  (g : Y' ⟶ Y) (hg : g ≫ πY = πY') (β : V'.I₀ → V.I₀)
  (hβ : ∀ j, coverOpens V' j ≤ g ⁻¹ᵁ coverOpens V (β j))
  (k : P' ⟶ P) (hk : k ≫ πP = πP') (hk₁ : k ≫ p₁ = p₁' ≫ f) (hk₂ : k ≫ p₂ = p₂' ≫ g)

local notation "W" => productAffineCover hP U V
local notation "W'" => productAffineCover hP' U' V'

include hk₁ hk₂ hα hβ in
/-- The product of compatible chart assignments is compatible with the
product morphism on the two affine product covers. -/
lemma productAffineCover_le_preimage (ij : U'.I₀ × V'.I₀) :
    coverOpens (W') ij ≤ k ⁻¹ᵁ coverOpens (W) (Prod.map α β ij) := by
  rw [coverOpens_productAffineCover, coverOpens_productAffineCover, Scheme.Hom.preimage_inf,
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hk₁, hk₂,
    Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
  exact inf_le_inf (p₁'.preimage_mono (hα ij.1)) (p₂'.preimage_mono (hβ ij.2))

local notation "γ" => Prod.map α β
local notation "hγ" => productAffineCover_le_preimage hP hP' U V U' V' f α hα g β hβ k hk₁ hk₂

/-- The total pullback on an included cochain is the cochain pullback. -/
private lemma exteriorCechTotalPullback_ιTotal (c m n : ℕ) (h : c + m = n)
    (z : Cochains (W) (exteriorForms πP m) c) :
    ((exteriorCechTotalPullback (U := W') (V := W) k hk (γ) (hγ)).f n).hom
        ((exteriorCechBicomplex πP (W)).ιTotal up c m n h z) =
      (exteriorCechBicomplex πP' (W')).ιTotal up c m n h
        (pullExteriorCochain (U := W') (V := W) k hk (γ) (hγ) c m z) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex₂.ιTotal_map _ _ (exteriorCechBicomplexPullback (U := W') (V := W) k hk (γ) (hγ)) up c m n h) z

variable [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀]
  [IsSeparated πX'] [IsSeparated πY'] [Finite U'.I₀] [Finite V'.I₀]

omit [Finite U.I₀] [Finite V.I₀] [Finite U'.I₀] [Finite V'.I₀] in
include hg hk₂ in
/-- The pullback of the front and back product cochain along the product
morphism is the product cochain of the two pullbacks. -/
lemma pullExteriorCochain_affineProductExteriorCochain (p q a b : ℕ)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q) :
    pullExteriorCochain (U := W') (V := W) k hk (γ) (hγ) (p + q) (a + b)
        (affineProductExteriorCochain hπ hP U V p q a b x y) =
      affineProductExteriorCochain hπ' hP' U' V' p q a b
        (pullExteriorCochain f hf α hα p a x) (pullExteriorCochain g hg β hβ q b y) := by
  funext σ
  apply Subtype.ext
  have h₀ := coe_affineProductExteriorCochain hπ hP U V p q a b x y ((γ) ∘ σ)
  have h₁ := coe_affineProductExteriorCochain hπ' hP' U' V' p q a b
    (pullExteriorCochain f hf α hα p a x) (pullExteriorCochain g hg β hβ q b y) σ
  dsimp only at h₀ h₁
  have hL : pullExteriorCochain (U := W') (V := W) k hk (γ) (hγ) (p + q) (a + b)
      (affineProductExteriorCochain hπ hP U V p q a b x y) σ =
      mapExterior (tupleAlgHomOver (U := W') (V := W) k hk (γ) (hγ) σ) (a + b)
        (affineProductExteriorCochain hπ hP U V p q a b x y ((γ) ∘ σ)) := rfl
  rw [hL, coe_mapExterior_of_coe_eq_mul _ _ _ _ h₀, h₁]
  have hx : pullExteriorCochain f hf α hα p a x (frontTuple U' V' σ) =
      mapExterior (tupleAlgHomOver f hf α hα (frontTuple U' V' σ)) a
        (x (α ∘ frontTuple U' V' σ)) := rfl
  have hy : pullExteriorCochain g hg β hβ q b y (backTuple U' V' σ) =
      mapExterior (tupleAlgHomOver g hg β hβ (backTuple U' V' σ)) b
        (y (β ∘ backTuple U' V' σ)) := rfl
  rw [hx, hy]
  refine congrArg₂ (· * ·) (congrArg Subtype.val ?_) (congrArg Subtype.val ?_)
  · apply mapExterior_comp_eq
    exact sectionAlgHomOver_comp_eq_comp k p₁ p₁' f hk₁ _ _ _ _ _ _ _ _
  · apply mapExterior_comp_eq
    exact sectionAlgHomOver_comp_eq_comp k p₂ p₂' g hk₂ _ _ _ _ _ _ _ _

omit [IsSeparated πX] [IsSeparated πY] [IsSeparated πX'] [IsSeparated πY']
  [Finite U.I₀] [Finite V.I₀] [Finite U'.I₀] [Finite V'.I₀] in
private lemma bicomplexPullback_apply {Z Z' : Scheme.{u}}
    {πZ : Z ⟶ Spec (CommRingCat.of R)} {πZ' : Z' ⟶ Spec (CommRingCat.of R)}
    {D : Scheme.AffineOpenCover.{u} Z} {D' : Scheme.AffineOpenCover.{u} Z'}
    (e : Z' ⟶ Z) (he : e ≫ πZ = πZ') (δ : D'.I₀ → D.I₀)
    (hδ : ∀ i, coverOpens D' i ≤ e ⁻¹ᵁ coverOpens D (δ i)) (p a : ℕ)
    (x : Cochains D (exteriorForms πZ a) p) :
    (((exteriorCechBicomplexPullback e he δ hδ).f p).f a).hom x =
      pullExteriorCochain e he δ hδ p a x :=
  rfl

/-- Two linear maps out of a term of the tensor of the totals agree when they
agree on the included pure tensors. -/
private lemma tensorOfTotals_linearMap_ext {K L : HomologicalComplex₂ (ModuleCat.{u} R) up up}
    (n : ℕ) {M : Type u} [AddCommGroup M] [Module R M]
    {F G : (tensorOfTotals K L).X n →ₗ[R] M}
    (h : ∀ p q a b (hn : p + a + (q + b) = n) (x : (K.X p).X a) (y : (L.X q).X b),
      F (tensorTotalInclusion K L p q a b n hn x y) = G (tensorTotalInclusion K L p q a b n hn x y)) :
    F = G :=
  congrArg ModuleCat.Hom.hom
    (tensorOfTotals_hom_ext K L n (M := ModuleCat.of R M) (f := ModuleCat.ofHom F)
      (g := ModuleCat.ofHom G) h)

include hg hk₂ in
/-- The product comparison on an included pure tensor commutes with the
pullbacks along the product morphism. -/
private lemma productTensorToAffineCover_pullback_tensorTotalInclusion
    (p q a b n : ℕ) (h : p + a + (q + b) = n)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q) :
    productTensorToAffineCover hπ' hP' U' V' n
        (((tensorOfTotalsMap (exteriorCechBicomplexPullback f hf α hα)
          (exteriorCechBicomplexPullback g hg β hβ)).f n).hom
          (tensorTotalInclusion (exteriorCechBicomplex πX U) (exteriorCechBicomplex πY V)
            p q a b n h x y)) =
      ((exteriorCechTotalPullback (U := W') (V := W) k hk (γ) (hγ)).f n).hom
        (productTensorToAffineCover hπ hP U V n
          (tensorTotalInclusion (exteriorCechBicomplex πX U) (exteriorCechBicomplex πY V)
            p q a b n h x y)) := by
  rw [tensorOfTotalsMap_tensorTotalInclusion, bicomplexPullback_apply, bicomplexPullback_apply,
    productTensorToAffineCover_ι_tmul, productTensorToAffineCover_ι_tmul, map_smul,
    exteriorCechTotalPullback_ιTotal hP hP' U V U' V' f α hα g β hβ k hk hk₁ hk₂,
    pullExteriorCochain_affineProductExteriorCochain hπ hP hπ' hP' U V U' V' f hf α hα g hg β hβ
      k hk hk₁ hk₂]

omit [IsSeparated πX] [IsSeparated πY] [Finite U.I₀] [Finite V.I₀]
  [IsSeparated πX'] [IsSeparated πY'] [Finite U'.I₀] [Finite V'.I₀] in
/-- Extension from included pure tensors, with the four linear maps as variables
of exactly the types of the maps in the naturality statement. -/
private lemma pullback_of_generators (n : ℕ)
    (Θ : type_of% (productTensorToAffineCover hπ hP U V n))
    (Θ' : type_of% (productTensorToAffineCover hπ' hP' U' V' n))
    (Φ : type_of% ((tensorOfTotalsMap (exteriorCechBicomplexPullback f hf α hα)
          (exteriorCechBicomplexPullback g hg β hβ)).f n).hom)
    (Ψ : type_of% ((exteriorCechTotalPullback (U := W') (V := W) k hk (γ) (hγ)).f n).hom)
    (h : ∀ p q a b (hn : p + a + (q + b) = n)
      (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q),
      Θ' (Φ (tensorTotalInclusion (exteriorCechBicomplex πX U) (exteriorCechBicomplex πY V)
          p q a b n hn x y)) =
        Ψ (Θ (tensorTotalInclusion (exteriorCechBicomplex πX U) (exteriorCechBicomplex πY V)
          p q a b n hn x y)))
    (x : (tensorOfTotals (exteriorCechBicomplex πX U) (exteriorCechBicomplex πY V)).X n) :
    Θ' (Φ x) = Ψ (Θ x) := by
  have hlin : Θ'.comp Φ = Ψ.comp Θ := by
    apply tensorOfTotals_linearMap_ext
    intro p q a b hn x y
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    exact h p q a b hn x y
  have hx := LinearMap.congr_fun hlin x
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hx
  exact hx

include hg hk₂ in
/-- The de Rham product comparison is natural for product morphisms with
compatible chart assignments: pulling back the two factors and then comparing
equals comparing and then pulling back along the product morphism. -/
theorem productTensorToAffineCover_pullback (n : ℕ)
    (x : (tensorOfTotals (exteriorCechBicomplex πX U) (exteriorCechBicomplex πY V)).X n) :
    productTensorToAffineCover hπ' hP' U' V' n
        (((tensorOfTotalsMap (exteriorCechBicomplexPullback f hf α hα)
          (exteriorCechBicomplexPullback g hg β hβ)).f n).hom x) =
      ((exteriorCechTotalPullback (U := W') (V := W) k hk (γ) (hγ)).f n).hom
        (productTensorToAffineCover hπ hP U V n x) :=
  pullback_of_generators (n := n)
    (Θ := productTensorToAffineCover hπ hP U V n) (Θ' := productTensorToAffineCover hπ' hP' U' V' n)
    (Φ := ((tensorOfTotalsMap (exteriorCechBicomplexPullback f hf α hα)
      (exteriorCechBicomplexPullback g hg β hβ)).f n).hom)
    (Ψ := ((exteriorCechTotalPullback (U := W') (V := W) k hk (γ) (hγ)).f n).hom)
    (h := fun p q a b hn x y => productTensorToAffineCover_pullback_tensorTotalInclusion hπ hP hπ' hP'
      U V U' V' f hf α hα g hg β hβ k hk hk₁ hk₂ p q a b n hn x y) (x := x)

end Product

end Langlands.AlgebraicGeometry.AffineCechDeRham
