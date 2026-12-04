import Langlands.MathlibBase
import Langlands.CategoryTheory.MappingConeTensorTriangle
import Langlands.CategoryTheory.DerivedConeTriangleUnit
import Langlands.CategoryTheory.DerivedConeExchange
import Mathlib.CategoryTheory.Localization.Bifunctor

/-!
# Derived cone triangles and tensor products

For a natural transformation `τ : F ⟶ G` of additive functors between Grothendieck abelian
monoidal categories, with chain-level comparisons `F K ⊗ F P ⟶ F (K ⊗ P)` and
`G K ⊗ F P ⟶ G (K ⊗ P)` compatible with `τ` (`ChainTensorData`), and a functor
`Λ : D(C) ⥤ D(D)` computed by `F` on K-flat complexes, this file constructs a morphism of triangles
`T(K) ⊗ Λ(X) ⟶ T(K ⊗ X)` natural in `K` and `X`, where `T` is the derived cone triangle
`DerivedCone.derivedConeTriangle τ` (`derivedConeTensorHom`). It is built on K-injective `K` and
K-flat `X` from the mapping cone triangles of complexes (`dChainApp`) and extended to the derived
category through the localization functors (`Localization.lift₂NatTrans`).
-/

noncomputable section

universe w v u w' v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory

namespace Langlands.DerivedTensorCone

section Paste

theorem paste₄ {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ X₄ Y₀ Y₁ Y₂ Y₃ Y₄ : 𝒞} {a₁ : X₀ ⟶ X₁}
    {a₂ : X₁ ⟶ X₂} {a₃ : X₂ ⟶ X₃} {a₄ : X₃ ⟶ X₄} {b₁ : Y₀ ⟶ Y₁} {b₂ : Y₁ ⟶ Y₂} {b₃ : Y₂ ⟶ Y₃}
    {b₄ : Y₃ ⟶ Y₄} {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {v₂ : X₂ ⟶ Y₂} {v₃ : X₃ ⟶ Y₃} {v₄ : X₄ ⟶ Y₄}
    (h₁ : v₀ ≫ b₁ = a₁ ≫ v₁) (h₂ : v₁ ≫ b₂ = a₂ ≫ v₂) (h₃ : v₂ ≫ b₃ = a₃ ≫ v₃)
    (h₄ : v₃ ≫ b₄ = a₄ ≫ v₄) :
    v₀ ≫ b₁ ≫ b₂ ≫ b₃ ≫ b₄ = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ v₄ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]
  simp only [Category.assoc]

end Paste

section TriangleMap

open CochainComplex

variable {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] [HasBinaryBiproducts 𝒜]

theorem triangleMap_comp_eq {K₁ L₁ K₂ L₂ K₂' L₂' K₃ L₃ : CochainComplex 𝒜 ℤ} {φ₁ : K₁ ⟶ L₁}
    {φ₂ : K₂ ⟶ L₂} {φ₂' : K₂' ⟶ L₂'} {φ₃ : K₃ ⟶ L₃} {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂}
    {a' : K₂ ⟶ K₃} {b' : L₂ ⟶ L₃} {c : K₁ ⟶ K₂'} {d : L₁ ⟶ L₂'} {c' : K₂' ⟶ K₃}
    {d' : L₂' ⟶ L₃} (h : φ₁ ≫ b = a ≫ φ₂) (h' : φ₂ ≫ b' = a' ≫ φ₃)
    (k : φ₁ ≫ d = c ≫ φ₂') (k' : φ₂' ≫ d' = c' ≫ φ₃) (ha : a ≫ a' = c ≫ c')
    (hb : b ≫ b' = d ≫ d') :
    mappingCone.triangleMap φ₁ φ₂ a b h ≫ mappingCone.triangleMap φ₂ φ₃ a' b' h' =
      mappingCone.triangleMap φ₁ φ₂' c d k ≫ mappingCone.triangleMap φ₂' φ₃ c' d' k' := by
  rw [DerivedCone.triangleMap_comp _ _ _ _ _ _ _ _ _ (by rw [reassoc_of% h, h', Category.assoc]),
    DerivedCone.triangleMap_comp _ _ _ _ _ _ _ _ _ (by rw [reassoc_of% k, k', Category.assoc])]
  exact DerivedCone.triangleMap_congr _ _ ha hb _ _

end TriangleMap

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [IsGrothendieckAbelian.{v'} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]

local instance hasColimitsOfSize_derivedConeTensor_C : HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

local instance hasColimitsOfSize_derivedConeTensor_D : HasColimitsOfSize.{0, 0} D :=
  hasColimitsOfSizeShrink D

variable {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

/-- Chain-level compatibility of a natural transformation `τ : F ⟶ G` with tensor products:
maps `a : F K ⊗ F P ⟶ F (K ⊗ P)` and `b : G K ⊗ F P ⟶ G (K ⊗ P)` of complexes, natural in `K` and
`P`, with `(τ_K ⊗ 𝟙) ≫ b = a ≫ τ_{K ⊗ P}`. -/
structure ChainTensorData where
  /-- The comparison `F K ⊗ F P ⟶ F (K ⊗ P)`. -/
  a (K P : CochainComplex C ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).obj K ⊗ (F.mapHomologicalComplex (.up ℤ)).obj P ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj (K ⊗ P)
  /-- The comparison `G K ⊗ F P ⟶ G (K ⊗ P)`. -/
  b (K P : CochainComplex C ℤ) :
    (G.mapHomologicalComplex (.up ℤ)).obj K ⊗ (F.mapHomologicalComplex (.up ℤ)).obj P ⟶
      (G.mapHomologicalComplex (.up ℤ)).obj (K ⊗ P)
  comm (K P : CochainComplex C ℤ) :
    ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K ▷
        (F.mapHomologicalComplex (.up ℤ)).obj P) ≫ b K P =
      a K P ≫ (NatTrans.mapHomologicalComplex τ (.up ℤ)).app (K ⊗ P)
  a_natural_left {K K' : CochainComplex C ℤ} (f : K ⟶ K') (P : CochainComplex C ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).map f ▷ (F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        a K' P = a K P ≫ (F.mapHomologicalComplex (.up ℤ)).map (f ▷ P)
  a_natural_right (K : CochainComplex C ℤ) {P P' : CochainComplex C ℤ} (g : P ⟶ P') :
    ((F.mapHomologicalComplex (.up ℤ)).obj K ◁ (F.mapHomologicalComplex (.up ℤ)).map g) ≫
        a K P' = a K P ≫ (F.mapHomologicalComplex (.up ℤ)).map (K ◁ g)
  b_natural_left {K K' : CochainComplex C ℤ} (f : K ⟶ K') (P : CochainComplex C ℤ) :
    ((G.mapHomologicalComplex (.up ℤ)).map f ▷ (F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        b K' P = b K P ≫ (G.mapHomologicalComplex (.up ℤ)).map (f ▷ P)
  b_natural_right (K : CochainComplex C ℤ) {P P' : CochainComplex C ℤ} (g : P ⟶ P') :
    ((G.mapHomologicalComplex (.up ℤ)).obj K ◁ (F.mapHomologicalComplex (.up ℤ)).map g) ≫
        b K P' = b K P ≫ (G.mapHomologicalComplex (.up ℤ)).map (K ◁ g)

section Derived

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

omit [IsGrothendieckAbelian.{v'} D] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalClosed C] [BraidedCategory C] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalClosed D] [BraidedCategory D] in
/-- The component at a complex `K` of the comparison from the image of the mapping cone triangle
of `τ_K` to the derived cone triangle of `τ` at `Q K`, with source and target written through
`Q.mapTriangle` and `derivedConeTriangle τ`. -/
def coneUnitApp (K : CochainComplex C ℤ) :
    Q.mapTriangle.obj ((DerivedCone.mappingConeTriangleFunctor τ).obj K) ⟶
      (DerivedCone.derivedConeTriangle τ).obj (Q.obj K) :=
  (DerivedCone.derivedConeTriangleUnit.{v} τ).app K

omit [IsGrothendieckAbelian.{v'} D] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalClosed C] [BraidedCategory C] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalClosed D] [BraidedCategory D] in
theorem coneUnitApp_naturality {K K' : CochainComplex C ℤ} (f : K ⟶ K') :
    Q.mapTriangle.map ((DerivedCone.mappingConeTriangleFunctor τ).map f) ≫ coneUnitApp τ K' =
      coneUnitApp τ K ≫ (DerivedCone.derivedConeTriangle τ).map (Q.map f) :=
  (DerivedCone.derivedConeTriangleUnit.{v} τ).naturality f

variable [Abelian.HasFunctorialFlatResolution D]

section TensorTriangle

variable (D) in
/-- The triangles `(- ⊗ Y)(T)` as a functor of the triangle `T` and of the object `Y` of the
derived category. -/
def tensorTriangleBifunctor :
    Triangle (DerivedCategory D) ⥤ DerivedCategory D ⥤ Triangle (DerivedCategory D) where
  obj T :=
    { obj Y := ((curriedTensor (DerivedCategory D)).flip.obj Y).mapTriangle.obj T
      map g := (DerivedCone.mapTriangleNatTrans ((curriedTensor (DerivedCategory D)).flip.map g)).app T
      map_id Y := by
        refine Triangle.hom_ext _ _ ?_ ?_ ?_ <;>
          exact MonoidalCategory.whiskerLeft_id _ _
      map_comp g g' := by
        refine Triangle.hom_ext _ _ ?_ ?_ ?_ <;>
          exact MonoidalCategory.whiskerLeft_comp _ _ _ }
  map u :=
    { app Y := ((curriedTensor (DerivedCategory D)).flip.obj Y).mapTriangle.map u
      naturality Y Y' g :=
        ((DerivedCone.mapTriangleNatTrans ((curriedTensor (DerivedCategory D)).flip.map g)).naturality
          u).symm }
  map_id T := by
    ext Y : 2
    exact ((curriedTensor (DerivedCategory D)).flip.obj Y).mapTriangle.map_id T
  map_comp u u' := by
    ext Y : 2
    exact ((curriedTensor (DerivedCategory D)).flip.obj Y).mapTriangle.map_comp u u'

end TensorTriangle

variable {τ} (t : ChainTensorData τ)

open CochainComplex

/-- The comparison, for complexes `K` and `P`, from the image of the mapping cone triangle of
`τ_K` tensored with `Q (F P)` to the derived cone triangle of `τ` at `Q (K ⊗ P)`. -/
def chainConeTensorHom (K P : CochainComplex C ℤ) :
    ((curriedTensor (DerivedCategory D)).flip.obj
        (Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P))).mapTriangle.obj
        (Q.mapTriangle.obj ((DerivedCone.mappingConeTriangleFunctor τ).obj K)) ⟶
      (DerivedCone.derivedConeTriangle τ).obj (Q.obj (K ⊗ P)) :=
  tensorMappingConeTriangleHom ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K)
      ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
    Q.mapTriangle.map (mappingCone.triangleMap _ _ (t.a K P) (t.b K P) (t.comm K P)) ≫
    coneUnitApp τ (K ⊗ P)

theorem chainConeTensorHom_naturality_left {K K' : CochainComplex C ℤ} (f : K ⟶ K')
    (P : CochainComplex C ℤ) :
    ((curriedTensor (DerivedCategory D)).flip.obj
        (Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P))).mapTriangle.map
        (Q.mapTriangle.map ((DerivedCone.mappingConeTriangleFunctor τ).map f)) ≫
      chainConeTensorHom t K' P =
    chainConeTensorHom t K P ≫ (DerivedCone.derivedConeTriangle τ).map (Q.map (f ▷ P)) := by
  have h₁ := tensorMappingConeTriangleHom_naturality
    ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K)
    ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K')
    ((F.mapHomologicalComplex (.up ℤ)).map f) ((G.mapHomologicalComplex (.up ℤ)).map f)
    ((NatTrans.mapHomologicalComplex τ (.up ℤ)).naturality f).symm
    ((F.mapHomologicalComplex (.up ℤ)).obj P)
  have h₂' : mappingCone.triangleMap _ _
        (HomologicalComplex.mapBifunctorMap ((F.mapHomologicalComplex (.up ℤ)).map f)
          (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj P)) (curriedTensor D) (.up ℤ))
        (HomologicalComplex.mapBifunctorMap ((G.mapHomologicalComplex (.up ℤ)).map f)
          (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj P)) (curriedTensor D) (.up ℤ))
        (mapBifunctorMap_comm _ _ _ _
          ((NatTrans.mapHomologicalComplex τ (.up ℤ)).naturality f).symm _) ≫
      mappingCone.triangleMap _ _ (t.a K' P) (t.b K' P) (t.comm K' P) =
      mappingCone.triangleMap _ _ (t.a K P) (t.b K P) (t.comm K P) ≫
        (DerivedCone.mappingConeTriangleFunctor τ).map (f ▷ P) :=
    triangleMap_comp_eq _ _ _ _ (t.a_natural_left f P) (t.b_natural_left f P)
  have h₂ := (Functor.map_comp Q.mapTriangle _ _).symm.trans
    ((congrArg Q.mapTriangle.map h₂').trans (Functor.map_comp Q.mapTriangle _ _))
  have h₃ := coneUnitApp_naturality τ (f ▷ P)
  have key := DerivedCone.paste₃ h₁ h₂ h₃
  rw [chainConeTensorHom, chainConeTensorHom]
  exact key

theorem chainConeTensorHom_naturality_right (K : CochainComplex C ℤ)
    {P P' : CochainComplex C ℤ} (g : P ⟶ P') :
    (DerivedCone.mapTriangleNatTrans ((curriedTensor (DerivedCategory D)).flip.map
        (Q.map ((F.mapHomologicalComplex (.up ℤ)).map g)))).app
        (Q.mapTriangle.obj ((DerivedCone.mappingConeTriangleFunctor τ).obj K)) ≫
      chainConeTensorHom t K P' =
    chainConeTensorHom t K P ≫ (DerivedCone.derivedConeTriangle τ).map (Q.map (K ◁ g)) := by
  have h₁ := tensorMappingConeTriangleHom_naturality_right
    ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) ((F.mapHomologicalComplex (.up ℤ)).map g)
  have h₂' : mappingCone.triangleMap _ _
        (HomologicalComplex.mapBifunctorMap (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K))
          ((F.mapHomologicalComplex (.up ℤ)).map g) (curriedTensor D) (.up ℤ))
        (HomologicalComplex.mapBifunctorMap (𝟙 ((G.mapHomologicalComplex (.up ℤ)).obj K))
          ((F.mapHomologicalComplex (.up ℤ)).map g) (curriedTensor D) (.up ℤ))
        (mapBifunctorMap_interchange _ _) ≫
      mappingCone.triangleMap _ _ (t.a K P') (t.b K P') (t.comm K P') =
      mappingCone.triangleMap _ _ (t.a K P) (t.b K P) (t.comm K P) ≫
        (DerivedCone.mappingConeTriangleFunctor τ).map (K ◁ g) :=
    triangleMap_comp_eq _ _ _ _ (t.a_natural_right K g) (t.b_natural_right K g)
  have h₂ := (Functor.map_comp Q.mapTriangle _ _).symm.trans
    ((congrArg Q.mapTriangle.map h₂').trans (Functor.map_comp Q.mapTriangle _ _))
  have h₃ := coneUnitApp_naturality τ (K ◁ g)
  have key := DerivedCone.paste₃ h₁ h₂ h₃
  rw [chainConeTensorHom, chainConeTensorHom]
  exact key


section Descent

variable [Abelian.HasFunctorialFlatResolution C]

/-- The tensorator `Q K ⊗ Q P ≅ Q (K ⊗ P)` of the localization functor, for a K-flat complex
`P`. -/
def μIsoKFlat (K : CochainComplex C ℤ) (P : CochainComplex.KFlat C) :
    Q.obj K ⊗ Q.obj P.obj ≅ Q.obj (K ⊗ P.obj) :=
  haveI := isIso_μ_of_kFlat_right K P.obj P.property
  asIso (Functor.LaxMonoidal.μ Q K P.obj)

omit [Abelian.HasFunctorialFlatResolution D] in
theorem μIsoKFlat_inv_naturality_left {K K' : CochainComplex C ℤ} (f : K ⟶ K')
    (P : CochainComplex.KFlat C) :
    Q.map (f ▷ P.obj) ≫ (μIsoKFlat K' P).inv = (μIsoKFlat K P).inv ≫ (Q.map f ▷ Q.obj P.obj) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (Functor.LaxMonoidal.μ_natural_left Q f P.obj).symm

omit [Abelian.HasFunctorialFlatResolution D] in
theorem μIsoKFlat_inv_naturality_right (K : CochainComplex C ℤ) {P P' : CochainComplex.KFlat C}
    (g : P ⟶ P') :
    Q.map (K ◁ g.hom) ≫ (μIsoKFlat K P').inv =
      (μIsoKFlat K P).inv ≫ (Q.obj K ◁ Q.map g.hom) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (Functor.LaxMonoidal.μ_natural_right Q K g.hom).symm

variable (τ) in
/-- The isomorphism `derivedConeTriangleFac` at a K-injective complex, with source and target
written through `derivedConeTriangle τ` and `Q.mapTriangle`. -/
def facApp (I : CochainComplex.KInjectives C) :
    (DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj) ⟶
      Q.mapTriangle.obj ((DerivedCone.mappingConeTriangleFunctor τ).obj I.obj) :=
  (DerivedCone.derivedConeTriangleFac τ).hom.app I

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [IsGrothendieckAbelian.{v'} D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D]
  [BraidedCategory D] [Abelian.HasFunctorialFlatResolution D]
  [Abelian.HasFunctorialFlatResolution C] in
variable (τ) in
theorem facApp_naturality {I I' : CochainComplex.KInjectives C} (f : I ⟶ I') :
    (DerivedCone.derivedConeTriangle τ).map (Q.map f.hom) ≫ facApp τ I' =
      facApp τ I ≫ Q.mapTriangle.map ((DerivedCone.mappingConeTriangleFunctor τ).map f.hom) :=
  (DerivedCone.derivedConeTriangleFac τ).hom.naturality f

variable (Λ : DerivedCategory C ⥤ DerivedCategory D)
  (e : CochainComplex.ιKFlat C ⋙ Q ⋙ Λ ≅
    CochainComplex.ιKFlat C ⋙ F.mapHomologicalComplex (.up ℤ) ⋙ Q)

/-- The isomorphism `e` at a K-flat complex, with explicit source and target. -/
def eApp (P : CochainComplex.KFlat C) :
    Λ.obj (Q.obj P.obj) ⟶ Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P.obj) :=
  e.hom.app P

omit [IsGrothendieckAbelian.{v'} D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalClosed D] [BraidedCategory D] [Abelian.HasFunctorialFlatResolution D]
  [Abelian.HasFunctorialFlatResolution C] in
theorem eApp_naturality {P P' : CochainComplex.KFlat C} (g : P ⟶ P') :
    Λ.map (Q.map g.hom) ≫ eApp Λ e P' =
      eApp Λ e P ≫ Q.map ((F.mapHomologicalComplex (.up ℤ)).map g.hom) :=
  e.hom.naturality g

/-- The comparison, for a K-injective complex `I` and a K-flat complex `P`, from the derived cone
triangle of `τ` at `Q I` tensored with `Λ (Q P)` to the derived cone triangle of `τ` at
`Q I ⊗ Q P`. -/
def dChainApp (I : CochainComplex.KInjectives C) (P : CochainComplex.KFlat C) :
    ((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj (Q.obj P.obj))).mapTriangle.obj
        ((DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj)) ⟶
      (DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj ⊗ Q.obj P.obj) :=
  (DerivedCone.mapTriangleNatTrans ((curriedTensor (DerivedCategory D)).flip.map
      (eApp Λ e P))).app ((DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj)) ≫
    ((curriedTensor (DerivedCategory D)).flip.obj
        (Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P.obj))).mapTriangle.map (facApp τ I) ≫
    chainConeTensorHom t I.obj P.obj ≫
    (DerivedCone.derivedConeTriangle τ).map (μIsoKFlat I.obj P).inv

theorem dChainApp_naturality_left {I I' : CochainComplex.KInjectives C} (f : I ⟶ I')
    (P : CochainComplex.KFlat C) :
    ((curriedTensor (DerivedCategory D)).flip.obj (Λ.obj (Q.obj P.obj))).mapTriangle.map
        ((DerivedCone.derivedConeTriangle τ).map (Q.map f.hom)) ≫ dChainApp t Λ e I' P =
      dChainApp t Λ e I P ≫
        (DerivedCone.derivedConeTriangle τ).map (Q.map f.hom ▷ Q.obj P.obj) := by
  have h₁ := (DerivedCone.mapTriangleNatTrans ((curriedTensor (DerivedCategory D)).flip.map
      (eApp Λ e P))).naturality ((DerivedCone.derivedConeTriangle τ).map (Q.map f.hom))
  have h₂ := (Functor.map_comp ((curriedTensor (DerivedCategory D)).flip.obj
      (Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P.obj))).mapTriangle _ _).symm.trans
    ((congrArg ((curriedTensor (DerivedCategory D)).flip.obj
      (Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj P.obj))).mapTriangle.map
        (facApp_naturality τ f)).trans (Functor.map_comp _ _ _))
  have h₃ := chainConeTensorHom_naturality_left t f.hom P.obj
  have h₄ := (Functor.map_comp (DerivedCone.derivedConeTriangle τ) _ _).symm.trans
    ((congrArg (DerivedCone.derivedConeTriangle τ).map
      (μIsoKFlat_inv_naturality_left f.hom P)).trans (Functor.map_comp _ _ _))
  have key := paste₄ h₁ h₂ h₃ h₄
  rw [dChainApp, dChainApp]
  exact key

theorem dChainApp_naturality_right (I : CochainComplex.KInjectives C)
    {P P' : CochainComplex.KFlat C} (g : P ⟶ P') :
    (DerivedCone.mapTriangleNatTrans ((curriedTensor (DerivedCategory D)).flip.map
        (Λ.map (Q.map g.hom)))).app ((DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj)) ≫
        dChainApp t Λ e I P' =
      dChainApp t Λ e I P ≫
        (DerivedCone.derivedConeTriangle τ).map (Q.obj I.obj ◁ Q.map g.hom) := by
  have h₁ : (DerivedCone.mapTriangleNatTrans ((curriedTensor (DerivedCategory D)).flip.map
        (Λ.map (Q.map g.hom)))).app ((DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj)) ≫
      (DerivedCone.mapTriangleNatTrans ((curriedTensor (DerivedCategory D)).flip.map
        (eApp Λ e P'))).app ((DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj)) =
      (DerivedCone.mapTriangleNatTrans ((curriedTensor (DerivedCategory D)).flip.map
        (eApp Λ e P))).app ((DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj)) ≫
      (DerivedCone.mapTriangleNatTrans ((curriedTensor (DerivedCategory D)).flip.map
        (Q.map ((F.mapHomologicalComplex (.up ℤ)).map g.hom)))).app
          ((DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj)) :=
    (Functor.map_comp ((tensorTriangleBifunctor D).obj
      ((DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj))) _ _).symm.trans
    ((congrArg ((tensorTriangleBifunctor D).obj
      ((DerivedCone.derivedConeTriangle τ).obj (Q.obj I.obj))).map
        (eApp_naturality Λ e g)).trans (Functor.map_comp _ _ _))
  have h₂ := ((DerivedCone.mapTriangleNatTrans ((curriedTensor (DerivedCategory D)).flip.map
      (Q.map ((F.mapHomologicalComplex (.up ℤ)).map g.hom)))).naturality (facApp τ I)).symm
  have h₃ := chainConeTensorHom_naturality_right t I.obj g.hom
  have h₄ := (Functor.map_comp (DerivedCone.derivedConeTriangle τ) _ _).symm.trans
    ((congrArg (DerivedCone.derivedConeTriangle τ).map
      (μIsoKFlat_inv_naturality_right I.obj g)).trans (Functor.map_comp _ _ _))
  have key := paste₄ h₁ h₂ h₃ h₄
  rw [dChainApp, dChainApp]
  exact key

variable (τ) in
/-- The triangles `T(K) ⊗ Λ(X)`, for the derived cone triangle `T(K)` of `τ` at `K`, as a functor
of the two objects `K` and `X` of the derived category. -/
def sourceBifunctor :
    DerivedCategory C ⥤ DerivedCategory C ⥤ Triangle (DerivedCategory D) :=
  DerivedCone.derivedConeTriangle τ ⋙ tensorTriangleBifunctor D ⋙
    (Functor.whiskeringLeft _ _ _).obj Λ

variable (τ) in
/-- The derived cone triangles `T(K ⊗ X)` of `τ` as a functor of the two objects `K` and `X` of
the derived category. -/
def targetBifunctor :
    DerivedCategory C ⥤ DerivedCategory C ⥤ Triangle (DerivedCategory D) :=
  curriedTensor (DerivedCategory C) ⋙
    (Functor.whiskeringRight _ _ _).obj (DerivedCone.derivedConeTriangle τ)

/-- The comparisons `dChainApp` on K-injective and K-flat complexes, as a natural transformation
of bifunctors. -/
def dChain :
    (((Functor.whiskeringLeft₂ _).obj (CochainComplex.KInjectives.ι ⋙ Q)).obj
        (CochainComplex.ιKFlat C ⋙ Q)).obj (sourceBifunctor τ Λ) ⟶
      (((Functor.whiskeringLeft₂ _).obj (CochainComplex.KInjectives.ι ⋙ Q)).obj
        (CochainComplex.ιKFlat C ⋙ Q)).obj (targetBifunctor τ) where
  app I :=
    { app P := dChainApp t Λ e I P
      naturality _ _ g := dChainApp_naturality_right t Λ e I g }
  naturality _ _ f := by
    ext P : 2
    exact dChainApp_naturality_left t Λ e f P

/-- A bifunctor precomposed with two functors is a lifting of itself along them. -/
local instance liftingWhiskeringLeft₂ {C₁ C₂ D₁ D₂ E : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] [Category* E] (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂)
    (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂) (F' : D₁ ⥤ D₂ ⥤ E) :
    Localization.Lifting₂ L₁ L₂ W₁ W₂ ((((Functor.whiskeringLeft₂ E).obj L₁).obj L₂).obj F') F' :=
  ⟨Iso.refl _⟩

local instance containsIdentities_kInjectivesQuasiIso :
    (CochainComplex.KInjectives.quasiIso C).ContainsIdentities := by
  dsimp only [CochainComplex.KInjectives.quasiIso]
  infer_instance

local instance isLocalization_ιKFlat_Q :
    (CochainComplex.ιKFlat C ⋙ Q).IsLocalization (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat :=
  inferInstanceAs (((HomologicalComplex.quasiIso C (.up ℤ)).localizerMorphismKFlat.functor ⋙
    Q).IsLocalization _)

/-- The comparison `T(K) ⊗ Λ(X) ⟶ T(K ⊗ X)` of triangles of the derived category, natural in
both objects `K` and `X`: the natural transformation of bifunctors induced by `dChain` through the
localizations of K-injective and of K-flat complexes. -/
def derivedConeTensorHom : sourceBifunctor τ Λ ⟶ targetBifunctor τ :=
  Localization.lift₂NatTrans (CochainComplex.KInjectives.ι ⋙ Q) (CochainComplex.ιKFlat C ⋙ Q)
    (CochainComplex.KInjectives.quasiIso C) (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat _ _
    (sourceBifunctor τ Λ) (targetBifunctor τ) (dChain t Λ e)

theorem derivedConeTensorHom_app_app (I : CochainComplex.KInjectives C)
    (P : CochainComplex.KFlat C) :
    ((derivedConeTensorHom t Λ e).app (Q.obj I.obj)).app (Q.obj P.obj) = dChainApp t Λ e I P := by
  refine (Localization.lift₂NatTrans_app_app (CochainComplex.KInjectives.ι ⋙ Q)
    (CochainComplex.ιKFlat C ⋙ Q) (CochainComplex.KInjectives.quasiIso C)
    (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat _ _ (sourceBifunctor τ Λ) (targetBifunctor τ)
    (dChain t Λ e) I P).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

end Descent

end Derived

end Langlands.DerivedTensorCone
