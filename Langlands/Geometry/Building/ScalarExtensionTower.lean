import Langlands.Geometry.Building.AbsolutelySpecial
import Langlands.Geometry.Building.HenselianExtensionValuation
import Langlands.Geometry.Building.RootFunctionGaloisAction
import Langlands.GroupScheme.ComponentFieldEmbeddings

/-! # Factoring scalar extension through a common splitting field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.GaloisPointComparison

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  (G : GroupScheme (Spec (CommRingCat.of k)))

/-- Extension from the intermediate field carries original rational points to their
extensions directly from the base field. -/
@[simp]
theorem fieldEmbeddingSectionHom_rationalExtend [IsAffineHom G.X.hom] (g : rationalPoints G) :
    fieldEmbeddingSectionHom k ℓ K G (rationalExtend k ℓ G g) = rationalExtend k K G g := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply (baseChangeCoeffEquiv k K G).injective
  rw [baseChangeCoeffEquiv_fieldEmbeddingSectionHom, baseChangeCoeffEquiv_rationalExtend,
    baseChangeCoeffEquiv_rationalExtend, GaloisPoint.relativeExtend_extend]

end Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-- The factor of an embedding through a second embedding containing its range. -/
def embeddingThroughRange {A B C : Type u} (f : A ↪ C) (g : B ↪ C)
    (h : Set.range f ⊆ Set.range g) : A ↪ B where
  toFun x := (h (Set.mem_range_self x)).choose
  inj' := by
    intro x y heq
    apply f.injective
    exact ((h (Set.mem_range_self x)).choose_spec).symm.trans
      ((congrArg g heq).trans (h (Set.mem_range_self y)).choose_spec)

/-- The range factor gives back the original embedding after applying the second one. -/
@[simp]
theorem embeddingThroughRange_comp {A B C : Type u} (f : A ↪ C) (g : B ↪ C)
    (h : Set.range f ⊆ Set.range g) (x : A) : g (embeddingThroughRange f g h x) = f x :=
  (h (Set.mem_range_self x)).choose_spec

section SplitTower

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ G)

local notation "b" => algebraBaseMap k K
local notation "Gℓ" => baseChanged k ℓ G
local notation "G_K" => baseChanged k K G
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) j
local notation "vℓ" => henselianExtensionValuation hv hH ℓ
local notation "e" => henselianRamificationIndex hv hH ℓ

private instance sourceExtensionAffine : IsAffineHom (Gℓ).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance
private instance splittingExtensionAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k K))
  infer_instance

variable (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  [Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map j).hom.hom.left]
  {ω : Kˣ → ℝ}
  (D : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    (G := baseChanged k K G) ((GroupScheme.baseChange (algebraBaseMap k K)).map j) ω)
  (F : B.ReducedBuilding ↪ D.ReducedBuilding) (H : C.ReducedBuilding ↪ D.ReducedBuilding)
  (α : B.Apartment → D.Apartment) (β : C.Apartment → D.Apartment)

variable (hF : ∀ (g : rationalPoints G) (x : B.ReducedBuilding),
    F (g • x) = rationalExtend k K G g • F x)
  (hH' : ∀ (g : rationalPoints (baseChanged k ℓ G)) (x : C.ReducedBuilding),
    H (g • x) = fieldEmbeddingSectionHom k ℓ K G g • H x)
  (hα : ∀ x : B.Apartment, F (B.apartmentMap x) = D.apartmentMap (α x))
  (hβ : ∀ y : C.Apartment, H (C.apartmentMap y) = D.apartmentMap (β y))
  (hfix : ∀ (x : B.Apartment) (σ : K ≃ₐ[k] K),
    RootFunctionFamily.galoisAction k K T G σ (α x).val = (α x).val)
  (hβrange : Set.range β = {y | ∀ σ : K ≃ₐ[ℓ] K,
    RootFunctionFamily.galoisAction k K T G (σ.restrictScalars k) y.val = y.val})

include hfix hβrange in
/-- The fixed apartment for the smaller automorphism group contains the image
of the fixed apartment for the larger group. -/
theorem splitTower_apartment_range : Set.range α ⊆ Set.range β := by
  rintro _ ⟨x, rfl⟩
  rw [hβrange]
  exact fun σ => hfix x (σ.restrictScalars k)

include hF hH' hα hβ hfix hβrange in
/-- Translating the common-chart containment gives the containment of the two
full building images in the common split target. -/
theorem splitTower_building_range : Set.range F ⊆ Set.range H := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨g, a, rfl⟩ := B.exists_smul_apartmentMap x
  obtain ⟨y, hy⟩ := splitTower_apartment_range hv hH B j C D α β hfix hβrange (Set.mem_range_self a)
  refine ⟨rationalExtend k ℓ G g • C.apartmentMap y, ?_⟩
  rw [hH', fieldEmbeddingSectionHom_rationalExtend, hβ, hy, ← hα, hF]

/-- The reduced-building extension to the intermediate field, induced by the two
split extension maps carried to one common target. -/
def scalarExtensionThroughSplitTower : FiniteSeparableBuildingExtension B ℓ where
  valuation := vℓ
  valuation_surjective := henselianExtensionValuation_surjective hv hH ℓ
  ramificationIndex := e
  ramificationIndex_pos := (henselianRamificationIndex_spec hv hH ℓ).1
  valuation_base := henselianExtensionValuation_algebraMap hv hH ℓ
  target := C
  embedding := embeddingThroughRange F H
    (splitTower_building_range hv hH B j C D F H α β hF hH' hα hβ hfix hβrange)
  equivariant g x := by
    apply H.injective
    rw [embeddingThroughRange_comp, hH', embeddingThroughRange_comp,
      fieldEmbeddingSectionHom_rationalExtend, hF]

local notation "θ" => scalarExtensionThroughSplitTower hv hH B j C D F H α β hF hH' hα hβ hfix hβrange

/-- The diagram of reduced-building embeddings commutes. -/
@[simp]
theorem scalarExtensionThroughSplitTower_comp (x : B.ReducedBuilding) :
    H ((θ).embedding x) = F x :=
  embeddingThroughRange_comp F H
    (splitTower_building_range hv hH B j C D F H α β hF hH' hα hβ hfix hβrange) x

/-- An apartment map whose further extension agrees on the common split chart
is the apartment map of the factored reduced embedding. -/
theorem scalarExtensionThroughSplitTower_apartment (chart : B.Apartment → C.Apartment)
    (hchart : ∀ x, β (chart x) = α x) (x : B.Apartment) :
    (θ).embedding (B.apartmentMap x) = C.apartmentMap (chart x) := by
  apply H.injective
  rw [scalarExtensionThroughSplitTower_comp, hα, hβ, hchart]

/-- A direct equivariant map with the same comparison on the chart agrees on the
whole reduced building, by injectivity of the intermediate-to-split map. -/
theorem eq_scalarExtensionThroughSplitTower (f : B.ReducedBuilding → C.ReducedBuilding)
    (hf : ∀ (g : rationalPoints G) (x : B.ReducedBuilding),
      f (g • x) = rationalExtend k ℓ G g • f x)
    (hchart : ∀ x : B.Apartment, H (f (B.apartmentMap x)) = D.apartmentMap (α x)) :
    f = (θ).embedding := by
  funext x
  obtain ⟨g, a, rfl⟩ := B.exists_smul_apartmentMap x
  apply H.injective
  rw [hf, hH', fieldEmbeddingSectionHom_rationalExtend, hchart,
    scalarExtensionThroughSplitTower_comp, hF, hα]

end SplitTower

end Langlands.Geometry.Building
