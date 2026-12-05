import Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseInputs
import Langlands.Correspondence.Laumon.VanishingStalkActionComparison
import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyInputs
import Langlands.Correspondence.Laumon.FourierFiniteSpecialPoint
import Langlands.Correspondence.Laumon.LocalFourierLisseLiftInputs

/-!
# Reduction of the phase at infinity of the transform at the origin

This file proves `LocalFourierFiniteTargetPhaseReductionStatement`: the comparison of vanishing
cycles at a finite target point, the natural generic monodromy at the origin, the natural stalk
form of Laumon's Lemme (2.4.2.1) (ii) and the natural representative at infinity imply that
`X ↦ 𝓗⁻¹(𝓕ψ(K X))|η₀` lifts `F^(∞,0')` on the inputs `X ↦ 𝓗⁻¹(K X)|η_∞`.

The identification at `X` is the composite of four isomorphisms of degree `-1` stalks:
the monodromy of `𝓗⁻¹(K')|η₀` is the nearby stalk of `K'|_{S_0}` at `s̄`; the second arrow of
the specialization triangle identifies it with the vanishing stalk, because the special stalk
vanishes when the stalk of `K'` at the origin does; the restriction of
`FourierFiniteVanishingCyclesStatement` identifies the vanishing stalk with the stalk at
`(∞, s̄)` of the vanishing cycles of the shifted extended kernel; and the natural form of
Lemme (2.4.2.1) (ii), applied to the natural representative at infinity, identifies the latter
with `F^(∞,0')(𝓗⁻¹(K)|η_∞)`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Squares

variable {𝒞 : Type*} [Category 𝒞]

/-- Three commuting squares paste to a commuting rectangle. -/
theorem comm_sq_paste_three {P₁ P₂ Q₁ Q₂ R₁ R₂ U₁ U₂ : 𝒞}
    {a : P₁ ⟶ P₂} {b : Q₁ ⟶ Q₂} {c : R₁ ⟶ R₂} {d : U₁ ⟶ U₂}
    {f₁ : P₁ ⟶ Q₁} {f₂ : P₂ ⟶ Q₂} {g₁ : Q₁ ⟶ R₁} {g₂ : Q₂ ⟶ R₂}
    {h₁ : R₁ ⟶ U₁} {h₂ : R₂ ⟶ U₂}
    (hf : a ≫ f₂ = f₁ ≫ b) (hg : b ≫ g₂ = g₁ ≫ c) (hh : c ≫ h₂ = h₁ ≫ d) :
    a ≫ f₂ ≫ g₂ ≫ h₂ = (f₁ ≫ g₁ ≫ h₁) ≫ d := by
  rw [reassoc_of% hf, reassoc_of% hg, hh]
  simp only [Category.assoc]

/-- Three commuting squares whose horizontal sides are isomorphisms paste to a commuting square
whose horizontal sides are the composite isomorphisms. -/
theorem comm_sq_iso_trans_three {P₁ P₂ Q₁ Q₂ R₁ R₂ U₁ U₂ : 𝒞}
    {a : P₁ ⟶ P₂} {b : Q₁ ⟶ Q₂} {c : R₁ ⟶ R₂} {d : U₁ ⟶ U₂}
    {f₁ : P₁ ≅ Q₁} {f₂ : P₂ ≅ Q₂} {g₁ : Q₁ ≅ R₁} {g₂ : Q₂ ≅ R₂}
    {h₁ : R₁ ≅ U₁} {h₂ : R₂ ≅ U₂}
    (hf : a ≫ f₂.hom = f₁.hom ≫ b) (hg : b ≫ g₂.hom = g₁.hom ≫ c)
    (hh : c ≫ h₂.hom = h₁.hom ≫ d) :
    a ≫ (f₂ ≪≫ g₂ ≪≫ h₂).hom = (f₁ ≪≫ g₁ ≪≫ h₁).hom ≫ d := by
  simp only [Iso.trans_hom]
  exact comm_sq_paste_three hf hg hh

/-- A commuting square stays commuting after replacing its horizontal sides by equal maps. -/
theorem comm_sq_of_eq {P₁ P₂ Q₁ Q₂ : 𝒞} {a : P₁ ⟶ P₂} {b : Q₁ ⟶ Q₂}
    {f₁ f₁' : P₁ ⟶ Q₁} {f₂ f₂' : P₂ ⟶ Q₂} (h₁ : f₁ = f₁') (h₂ : f₂ = f₂')
    (h : a ≫ f₂' = f₁' ≫ b) : a ≫ f₂ = f₁ ≫ b := by
  subst h₁ h₂
  exact h

/-- A functor carries a commuting square to a commuting square. -/
theorem functor_map_comm {𝒟 : Type*} [Category 𝒟] (G : 𝒞 ⥤ 𝒟) {P₁ P₂ Q₁ Q₂ : 𝒞}
    {a : P₁ ⟶ P₂} {b : P₂ ⟶ Q₂} {c : P₁ ⟶ Q₁} {d : Q₁ ⟶ Q₂} (h : a ≫ b = c ≫ d) :
    G.map a ≫ G.map b = G.map c ≫ G.map d := by
  rw [← G.map_comp, ← G.map_comp, h]

end Squares

section Origin

variable (k : Type u) [Field k]

/-- The geometric special point of the identity chart of the henselian trait at the origin of
the dual line factors through the origin `fourierOrigin k`. -/
theorem finiteFourierTargetSpecialPoint_zero :
    finiteFourierTargetSpecialPoint k (0 : k) =
      (Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k k))) ≫ (fourierOrigin k).left := by
  have zeroSection : rationalPointHom k 0 =
      AffineSpace.zeroSection PUnit.{u + 1} (Spec (.of k)) := by
    rw [rationalPointHom, AffineSpace.zeroSection, map_zero]
    rfl
  have h : rationalPointHom k 0 ≫ fourierLineBaseChange k k =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) ≫ rationalPointHom k 0 := by
    change rationalPointHom k 0 ≫
        AffineSpace.map PUnit.{u + 1} (Spec.map (CommRingCat.ofHom (algebraMap k k))) = _
    simpa only [← zeroSection] using
      AffineSpace.zeroSection_comp_map (n := PUnit.{u + 1})
        (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  have h0 : rationalPointHom k 0 = (fourierOrigin k).left := by
    rw [rationalPointHom, map_zero]
    rfl
  rw [finiteFourierTargetSpecialPoint_eq, h, h0]
  exact (Category.assoc _ _ _).symm

end Origin

section Triangle

variable {k : Type u} [Field k] (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ] {A : Type u} [CommRing A] {ι' : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}

/-- For a functorial system of vanishing-cycles maps, the maps `Φ(g)` commute with the second
arrows `Ψ(K) ⟶ Φ(K)` of the vanishing-cycles triangles. -/
theorem VanishingCyclesMaps.mor₂_comp_map_of_isFunctorial (T : VanishingCyclesMaps ι' f)
    (hT : T.IsFunctorial)
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι' f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChart ι' f)))} (g : K ⟶ K') :
    (chartVanishingTriangle Λ f K).mor₂ ≫ T.map Λ g =
      ((traitNearbyModel ι' f).nearbyCycles Λ).map g ≫ (chartVanishingTriangle Λ f K').mor₂ := by
  obtain ⟨θ, -, h₂, h₃⟩ := hT.1 Λ g
  rw [← h₂, ← h₃]
  exact θ.comm₂

end Triangle

section PointIso

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- A commuting square of complexes of modules gives a commuting square in each degree of
cohomology. -/
theorem homologyFunctor_map_comm
    {M₁ M₂ M₃ M₄ : DerivedCategory (ModuleCat.{u + 1} (MonObj.Γ Λ))}
    {a : M₁ ⟶ M₂} {b : M₂ ⟶ M₄} {c : M₁ ⟶ M₃} {d : M₃ ⟶ M₄} (h : a ≫ b = c ≫ d) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map a ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map b =
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map c ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map d := by
  rw [← Functor.map_comp, ← Functor.map_comp, h]

/-- Degree `n` of the stalk coefficient complexes of two isomorphic complexes on a point. -/
def pointComplexCohomologyIso {F : Type u} [CommRing F]
    {C₁ C₂ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F))))} (e : C₁ ≅ C₂) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).obj
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj C₁)) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).obj
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj C₂)) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).mapIso
    ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.mapIso
      (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).mapIso e))

theorem pointComplexCohomologyIso_hom {F : Type u} [CommRing F]
    {C₁ C₂ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F))))} (e : C₁ ≅ C₂) (n : ℤ) :
    (pointComplexCohomologyIso Λ e n).hom =
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointComplexMap Λ e.hom) :=
  rfl

/-- The map of stalk coefficient complexes preserves composition. -/
theorem pointComplexMap_comp {F : Type u} [CommRing F]
    {C₁ C₂ C₃ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F))))} (a : C₁ ⟶ C₂) (b : C₂ ⟶ C₃) :
    pointComplexMap Λ (a ≫ b) = pointComplexMap Λ a ≫ pointComplexMap Λ b := by
  simp only [pointComplexMap, Functor.map_comp]

/-- A commuting square of complexes on a point gives a commuting square of stalk cohomology. -/
theorem homology_pointComplexMap_comm {F : Type u} [CommRing F]
    {C₁ C₂ C₃ C₄ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F))))}
    {a : C₁ ⟶ C₂} {b : C₂ ⟶ C₄} {c : C₁ ⟶ C₃} {d : C₃ ⟶ C₄} (h : a ≫ b = c ≫ d) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointComplexMap Λ a) ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointComplexMap Λ b) =
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointComplexMap Λ c) ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointComplexMap Λ d) :=
  homologyFunctor_map_comm Λ (by rw [← pointComplexMap_comp, ← pointComplexMap_comp, h]) n

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  {F : Type u} [CommRing F] (y : Spec (.of F) ⟶ strictChartSpecial (endStrictRingHom k) f)

/-- The identification of nearby and vanishing stalk cohomology by the second arrow of the
specialization triangle, at a point where that arrow is invertible, carries the map of nearby
stalks induced by `g` to the map of vanishing stalks induced by `g` and a functorial system. -/
theorem pointStalkCohomologyIsoOfIsIso_naturality
    (T : VanishingCyclesMaps (endStrictRingHom k) f) (hT : T.IsFunctorial)
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))} (g : K ⟶ K')
    (hK : IsIso (L((y)^*⟦Λ⟧).map (chartVanishingTriangle Λ f K).mor₂))
    (hK' : IsIso (L((y)^*⟦Λ⟧).map (chartVanishingTriangle Λ f K').mor₂)) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointComplexMap Λ (L((y)^*⟦Λ⟧).map
          (((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).map g))) ≫
      (pointStalkCohomologyIsoOfIsIso Λ y (chartVanishingTriangle Λ f K').mor₂ hK' n).hom =
    (pointStalkCohomologyIsoOfIsIso Λ y (chartVanishingTriangle Λ f K).mor₂ hK n).hom ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointComplexMap Λ (L((y)^*⟦Λ⟧).map (T.map Λ g))) := by
  have w : L((y)^*⟦Λ⟧).map (((traitNearbyModel (endStrictRingHom k) f).nearbyCycles Λ).map g) ≫
      L((y)^*⟦Λ⟧).map (chartVanishingTriangle Λ f K').mor₂ =
    L((y)^*⟦Λ⟧).map (chartVanishingTriangle Λ f K).mor₂ ≫ L((y)^*⟦Λ⟧).map (T.map Λ g) :=
    functor_map_comm L((y)^*⟦Λ⟧) (T.mor₂_comp_map_of_isFunctorial Λ hT g).symm
  exact comm_sq_of_eq (pointStalkCohomologyIsoOfIsIso_hom Λ y _ hK n)
    (pointStalkCohomologyIsoOfIsIso_hom Λ y _ hK' n) (homology_pointComplexMap_comm Λ w n)

end PointIso

section Stalks

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "ι₀" => endStrictRingHom k
local notation "S₀" => Spec (CommRingCat.of (endRing k))

/-- If the stalk of `M` at the origin vanishes, so does the stalk at `s̄` of the restriction of
`M|_{S_0}` to the special fibre of the identity chart of the henselian trait `S_0`. -/
theorem isZero_finiteTargetSpecialStalk_of_isZero_origin (M : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hM : IsZero ((boundedConstructibleUpperStar Λ ℓ (fourierOrigin k)).obj M)) :
    IsZero (L((finiteFourierTargetPoint k)^*⟦Λ⟧).obj
      (L(((traitNearbyModel ι₀ (𝟙 S₀)).i)^*⟦Λ⟧).obj
        (strictChartPullback Λ ι₀ (𝟙 S₀) (finiteTargetTraitComplex (k := k) (κ := k) ℓ (0 : k) M)))) := by
  let x := finiteFourierTargetPoint k
  let i := (traitNearbyModel ι₀ (𝟙 S₀)).i
  let q := strictChartProjection ι₀ (𝟙 S₀)
  let b := finiteFourierTargetTrait k k (0 : k)
  let r := Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k k))
  have hO : IsZero (L(((fourierOrigin k).left)^*⟦Λ⟧).obj M.obj) :=
    (boundedConstructible _).ι.map_isZero hM
  have e := (leftDerivedUpperStarComp Λ x i).symm.app _ ≪≫
    (leftDerivedUpperStarComp Λ (x ≫ i) q).symm.app _ ≪≫
    (leftDerivedUpperStarComp Λ ((x ≫ i) ≫ q) b).symm.app M.obj ≪≫
    eqToIso (congrArg (fun g => L((g)^*⟦Λ⟧).obj M.obj)
      (finiteFourierTargetSpecialPoint_zero k)) ≪≫
    (leftDerivedUpperStarComp Λ r (fourierOrigin k).left).app M.obj
  exact (L((r)^*⟦Λ⟧).map_isZero hO).of_iso e

/-- At `s̄`, the second arrow of the specialization triangle of `M|_{S_0}` is invertible when
the stalk of `M` at the origin vanishes. -/
theorem isIso_finiteTargetPoint_mor₂ (M : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hM : IsZero ((boundedConstructibleUpperStar Λ ℓ (fourierOrigin k)).obj M)) :
    IsIso (L((finiteFourierTargetPoint k)^*⟦Λ⟧).map
      (chartVanishingTriangle Λ (𝟙 S₀)
        (strictChartPullback Λ ι₀ (𝟙 S₀) (finiteTargetTraitComplex (k := k) (κ := k) ℓ (0 : k) M))).mor₂) :=
  isIso_pointMap_vanishingTriangle_mor₂ Λ (finiteTargetTraitComplex (k := k) (κ := k) ℓ (0 : k) M)
    (finiteFourierTargetPoint k) (isZero_finiteTargetSpecialStalk_of_isZero_origin ℓ M hM)

/-- The identification of the degree `-1` nearby and vanishing stalks at `s̄` of `M|_{S_0}`
by the second arrow of the specialization triangle, when the stalk of `M` at the origin
vanishes. -/
def finiteTargetNearbyVanishingIso (M : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hM : IsZero ((boundedConstructibleUpperStar Λ ℓ (fourierOrigin k)).obj M)) :
    finiteTargetNearbyStalkCohomology ℓ (0 : k) M (-1) ≅
      pointStalkCohomology Λ (𝟙 S₀)
        (vanishingCycles Λ (ι := ι₀) (𝟙 S₀) (finiteTargetTraitComplex (k := k) (κ := k) ℓ (0 : k) M))
        (finiteFourierTargetPoint k) (-1) :=
  pointStalkCohomologyIsoOfIsIso Λ (finiteFourierTargetPoint k) _
    (isIso_finiteTargetPoint_mor₂ ℓ M hM) (-1)

/-- The nearby-to-vanishing identification carries the canonical arithmetic action on nearby
cycles to the action of every compatible system on the vanishing cycles. -/
theorem finiteTargetNearbyVanishingIso_equivariant (M : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hM : IsZero ((boundedConstructibleUpperStar Λ ℓ (fourierOrigin k)).obj M))
    (T : VanishingCyclesMaps ι₀ (𝟙 S₀))
    (hT : T.IsSystem) (σ : Gal(endGenericClosure k/endField k)) :
    (DerivedCategory.homologyFunctor _ (-1)).map
        (rationalPointStalkAction Λ
          (chartNearbyCycles Λ ι₀ (𝟙 S₀) (finiteTargetTraitComplex (k := k) (κ := k) ℓ (0 : k) M))
          (nearbyCyclesAction Λ (𝟙 S₀) (finiteTargetTraitComplex (k := k) (κ := k) ℓ (0 : k) M))
          (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ) ≫
        (finiteTargetNearbyVanishingIso ℓ M hM).hom =
      (finiteTargetNearbyVanishingIso ℓ M hM).hom ≫
        (DerivedCategory.homologyFunctor _ (-1)).map
          (rationalPointStalkAction Λ
            (vanishingCycles Λ (ι := ι₀) (𝟙 S₀) (finiteTargetTraitComplex (k := k) (κ := k) ℓ (0 : k) M))
            (T.act Λ (finiteTargetTraitComplex (k := k) (κ := k) ℓ (0 : k) M))
            (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ) :=
  pointStalkCohomologyIsoOfIsIso_equivariant Λ (finiteFourierTargetPoint k)
    (nearbyCyclesAction Λ (𝟙 S₀) (finiteTargetTraitComplex (k := k) (κ := k) ℓ (0 : k) M))
    (T.act Λ (finiteTargetTraitComplex (k := k) (κ := k) ℓ (0 : k) M)) _
    (isIso_finiteTargetPoint_mor₂ ℓ M hM) (-1) σ
    (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois (Spec.map (CommRingCat.ofHom (endResidue k)))
      (Category.comp_id _) σ)
    (nearbyToVanishing_semilinear_of_isAction Λ (finiteTargetTraitComplex (k := k) (κ := k) ℓ (0 : k) M)
      (T.act Λ (finiteTargetTraitComplex (k := k) (κ := k) ℓ (0 : k) M)) (hT.2.1.1 Λ _) σ
      (strictRingGalois_comp_endStrictRingHom σ))

/-- The nearby-to-vanishing identification is natural: it carries the map of nearby stalks
induced by `g` to the map of vanishing stalks induced by `g` and a compatible system. -/
theorem finiteTargetNearbyVanishingIso_naturality (M : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hM : IsZero ((boundedConstructibleUpperStar Λ ℓ (fourierOrigin k)).obj M))
    (T : VanishingCyclesMaps ι₀ (𝟙 S₀))
    (hT : T.IsSystem) {M' : Dᵇc((fourierLine k).left)⟦Λ⟧}
    (hM' : IsZero ((boundedConstructibleUpperStar Λ ℓ (fourierOrigin k)).obj M'))
    (g : M ⟶ M') :
    (DerivedCategory.homologyFunctor _ (-1)).map (finiteTargetNearbyStalkMap ℓ g) ≫
        (finiteTargetNearbyVanishingIso ℓ M' hM').hom =
      (finiteTargetNearbyVanishingIso ℓ M hM).hom ≫
        (DerivedCategory.homologyFunctor _ (-1)).map
          (pointComplexMap Λ (L((finiteFourierTargetPoint k)^*⟦Λ⟧).map
            (T.map Λ (L((strictChartProjection ι₀ (𝟙 S₀))^*⟦Λ⟧).map
              (L((finiteFourierTargetTrait k k (0 : k))^*⟦Λ⟧).map
                ((boundedConstructible _).ι.map g)))))) :=
  pointStalkCohomologyIsoOfIsIso_naturality Λ (finiteFourierTargetPoint k) T hT.1
    (L((strictChartProjection ι₀ (𝟙 S₀))^*⟦Λ⟧).map
      (L((finiteFourierTargetTrait k k (0 : k))^*⟦Λ⟧).map ((boundedConstructible _).ι.map g)))
    (isIso_finiteTargetPoint_mor₂ ℓ M hM) (isIso_finiteTargetPoint_mor₂ ℓ M' hM') (-1)

end Stalks

section Restriction

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "S₀" => Spec (CommRingCat.of (endRing k))
local notation "q₀" => fourierTraitProjection (finiteFourierProjection k)
  (finiteFourierTargetTrait k k (0 : k))

/-- Degree `-1` of the restriction `RΦ_{η̄}(K') ⟶ RΦ(B_K[1])_{(∞, s̄)}` at the origin of the
dual line, when the restriction is invertible. -/
def finiteFourierOriginRestrictionIso (T : VanishingCyclesMaps (endStrictRingHom k) (𝟙 S₀))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (t : FiniteFourierExchangeThird ℓ ψ (0 : k) K)
    (h : IsIso (finiteFourierStalkRestriction ℓ T ψ (0 : k) K t)) :
    pointStalkCohomology Λ (𝟙 S₀) (finiteFourierTargetVanishingCycles ℓ ψ (0 : k) K)
        (finiteFourierTargetPoint k) (-1) ≅
      pointStalkCohomology Λ q₀ (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
        (finiteFourierInfinityStrictPoint k (0 : k)) (-1) :=
  pointComplexCohomologyIso Λ
    (@asIso _ _ _ _ (finiteFourierStalkRestriction ℓ T ψ (0 : k) K t) h) (-1)

theorem finiteFourierOriginRestrictionIso_hom
    (T : VanishingCyclesMaps (endStrictRingHom k) (𝟙 S₀))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (t : FiniteFourierExchangeThird ℓ ψ (0 : k) K)
    (h : IsIso (finiteFourierStalkRestriction ℓ T ψ (0 : k) K t)) :
    (finiteFourierOriginRestrictionIso ℓ ψ T K t h).hom =
      (DerivedCategory.homologyFunctor _ (-1)).map
        (pointComplexMap Λ (finiteFourierStalkRestriction ℓ T ψ (0 : k) K t)) :=
  rfl

/-- The restriction isomorphism intertwines the arithmetic actions of the two systems. -/
theorem finiteFourierOriginRestrictionIso_equivariant
    (S' : VanishingCyclesMaps (endStrictRingHom k) q₀)
    (T : VanishingCyclesMaps (endStrictRingHom k) (𝟙 S₀))
    (t : ∀ K : Dᵇc((fourierLine k).left)⟦Λ⟧, FiniteFourierExchangeThird ℓ ψ (0 : k) K)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (hK : IsFiniteFourierStalkComparison ℓ ψ (0 : k) S' T t K)
    (σ : Gal(endGenericClosure k/endField k)) :
    (DerivedCategory.homologyFunctor _ (-1)).map
        (rationalPointStalkAction Λ (finiteFourierTargetVanishingCycles ℓ ψ (0 : k) K)
          (T.act Λ (finiteFourierTargetComplex ℓ ψ (0 : k) K))
          (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ) ≫
        (finiteFourierOriginRestrictionIso ℓ ψ T K (t K) hK.2.2.1).hom =
      (finiteFourierOriginRestrictionIso ℓ ψ T K (t K) hK.2.2.1).hom ≫
        (DerivedCategory.homologyFunctor _ (-1)).map
          (rationalPointStalkAction Λ (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
            (S'.act Λ (finiteFourierChartKernel ℓ ψ (0 : k) K))
            (finiteFourierInfinityPoint k (0 : k)) (finiteFourierInfinityPoint_comp k (0 : k))
            σ) := by
  exact comm_sq_of_eq (finiteFourierOriginRestrictionIso_hom ℓ ψ T K (t K) hK.2.2.1)
    (finiteFourierOriginRestrictionIso_hom ℓ ψ T K (t K) hK.2.2.1)
    (homologyFunctor_map_comm (Profinite.padicAlgClRingObj ℓ) (hK.2.2.2.1 σ) (-1)).symm

/-- The restriction isomorphism is natural: it carries the map of vanishing stalks of the
transforms to the map of vanishing stalks of the shifted extended kernels. -/
theorem finiteFourierOriginRestrictionIso_naturality
    (S' : VanishingCyclesMaps (endStrictRingHom k) q₀)
    (T : VanishingCyclesMaps (endStrictRingHom k) (𝟙 S₀))
    (t : ∀ K : Dᵇc((fourierLine k).left)⟦Λ⟧, FiniteFourierExchangeThird ℓ ψ (0 : k) K)
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧}
    (hK : IsFiniteFourierStalkComparison ℓ ψ (0 : k) S' T t K)
    (hK' : IsFiniteFourierStalkComparison ℓ ψ (0 : k) S' T t K') (g : K ⟶ K') :
    (DerivedCategory.homologyFunctor _ (-1)).map
        (pointComplexMap Λ (L((finiteFourierTargetPoint k)^*⟦Λ⟧).map
          (T.map Λ (L((strictChartProjection (endStrictRingHom k) (𝟙 S₀))^*⟦Λ⟧).map
            (finiteFourierTargetComplexMap ℓ ψ (0 : k) g))))) ≫
        (finiteFourierOriginRestrictionIso ℓ ψ T K' (t K') hK'.2.2.1).hom =
      (finiteFourierOriginRestrictionIso ℓ ψ T K (t K) hK.2.2.1).hom ≫
        (DerivedCategory.homologyFunctor _ (-1)).map
          (finiteFourierOriginChartStalkMap ℓ ψ S' g) := by
  exact comm_sq_of_eq (finiteFourierOriginRestrictionIso_hom ℓ ψ T K (t K) hK.2.2.1)
    (finiteFourierOriginRestrictionIso_hom ℓ ψ T K' (t K') hK'.2.2.1)
    (homology_pointComplexMap_comm (Profinite.padicAlgClRingObj ℓ) (hK.2.2.2.2 K' g) (-1)).symm

end Restriction

section Chart

/-- **The stalk at `(∞, s̄)` of a perverse family, as a natural lift of `F^(∞,0')`.** Assume
the natural stalk form of Lemme (2.4.2.1) (ii) and the natural representative at infinity. Let
`S'` be a compatible system on the strict finite chart at the origin of the dual line, `S` a
local system and `K` a functor all of whose values are perverse. Then degree `-1` of the stalk
at `(∞, s̄)` of the vanishing cycles of the shifted extended kernel of `K X` is identified with
`F^(∞,0')(𝓗⁻¹(K X)|η_∞)`, intertwining the action of `S'` with that of `S`, naturally in `X`. -/
theorem finiteFourierOriginChartStalk_natural
    (hN2 : LocalFourierInfinityZeroNaturalStalkStatement.{u})
    (hN3 : CurvePerverseInfinityRepresentativeStatement.{u, v, w})
    (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ))
    (S' : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k (0 : k))))
    (hS' : S'.IsSystem) (S : LocalFourierSystem k) (C : Type v) [Category.{w} C]
    (K : C ⥤ Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ X : C, letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj (K.obj X))) :
    ∃ G : ∀ X : C,
        pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
          (fourierTraitProjection (finiteFourierProjection k)
            (finiteFourierTargetTrait k k (0 : k)))
          (finiteFourierChartVanishingCycles ℓ ψ (0 : k) (K.obj X))
          (finiteFourierInfinityStrictPoint k (0 : k)) (-1) ≅
        localFourierStalk ℓ ψ .infinityZero
          (localFourierInput ℓ ((K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1)).obj X)),
      (∀ (X : C) (σ : Gal(endGenericClosure k/endField k)),
        (DerivedCategory.homologyFunctor _ (-1)).map
            (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
              (finiteFourierChartVanishingCycles ℓ ψ (0 : k) (K.obj X))
              (S'.act (Profinite.padicAlgClRingObj ℓ) (finiteFourierChartKernel ℓ ψ (0 : k) (K.obj X)))
              (finiteFourierInfinityPoint k (0 : k)) (finiteFourierInfinityPoint_comp k (0 : k))
              σ) ≫ (G X).hom =
          (G X).hom ≫ localFourierStalkAction ℓ ψ .infinityZero S
            (localFourierInput ℓ ((K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1)).obj X))
            σ) ∧
      ∀ (X Y : C) (g : X ⟶ Y),
        (DerivedCategory.homologyFunctor _ (-1)).map
            (finiteFourierOriginChartStalkMap ℓ ψ S' (K.map g)) ≫ (G Y).hom =
          (G X).hom ≫ localFourierStalkMap ℓ ψ .infinityZero S
            (localFourierLisseInputMap ℓ
              ((K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1)).map g)) := by
  have h₂ := hN2 k ℓ ψ S' S hS'
  have h₃ := hN3 k ℓ C K hK
  obtain ⟨e⟩ := h₃
  obtain ⟨d, hd, hdn⟩ := h₂
  exact ⟨fun X => d (K.obj X) ((K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1)).obj X)
      (e.app X),
    fun X σ => hd (K.obj X) ((K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1)).obj X)
      (e.app X) σ,
    fun X Y g => hdn (K.obj X) (K.obj Y)
      ((K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1)).obj X)
      ((K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1)).obj Y) (e.app X) (e.app Y)
      (K.map g) ((K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1)).map g)
      (e.hom.naturality g)⟩

end Chart

section Assembly

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fintype k] [Fact (ringChar k ≠ ℓ)]

/-- **Assembly of a lisse lift.** Let `θ X` identify the monodromy representation of `F X` with
modules `N X` carrying actions `act X`, naturally for maps `map g`. Isomorphisms `G X` from
`N X` to the local Fourier stalks of the inputs `I X` that intertwine the actions with those of
a local system `S` and the maps `map g` with the stalk maps of `S` make `F` a lisse lift of the
local Fourier phase `φ` on `I`. -/
theorem isLocalFourierLisseLift_of_stalkIso (ψ : AddChar k (PadicAlgCl ℓ))
    (φ : LocalFourierPhase) (S : LocalFourierSystem k) {e₁ e₂ : FourierEnd}
    {C : Type v} [Category.{w} C]
    (I : C ⥤ LocalFourierEndLisse k ℓ e₁) (F : C ⥤ LocalFourierEndLisse k ℓ e₂)
    (N : C → ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)))
    (act : ∀ X : C, Gal(endGenericClosure k/endField k) → (N X ⟶ N X))
    (map : ∀ X Y : C, (X ⟶ Y) → (N X ⟶ N Y))
    (θ : ∀ X : C, fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (F.obj X)
      ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj (N X))
    (hθ : ∀ X : C, IsLocalFourierStalkIdentification ℓ (act X)
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (F.obj X)) (θ X))
    (hθn : ∀ (X Y : C) (g : X ⟶ Y) x,
      θ Y (lisseStalkMap ℓ (endField k) (endGenericClosure k) (F.map g) x) =
        ((localFourierStalkScalars ℓ).map (map X Y g)).hom (θ X x))
    (G : ∀ X : C, N X ≅ localFourierStalk ℓ ψ φ (localFourierInput ℓ (I.obj X)))
    (hG : ∀ (X : C) (σ : Gal(endGenericClosure k/endField k)),
      act X σ ≫ (G X).hom =
        (G X).hom ≫ localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ (I.obj X)) σ)
    (hGn : ∀ (X Y : C) (g : X ⟶ Y),
      map X Y g ≫ (G Y).hom =
        (G X).hom ≫ localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I.map g))) :
    IsLocalFourierLisseLift ℓ ψ φ S I F := by
  refine ⟨fun X => (θ X).trans ((localFourierStalkScalars ℓ).mapIso (G X)).toLinearEquiv,
    fun X => IsLocalFourierStalkIdentification.trans_iso ℓ (hθ X) (G X) (hG X),
    fun X Y g x => ?_⟩
  calc ((localFourierStalkScalars ℓ).map (G Y).hom).hom
        (θ Y (lisseStalkMap ℓ (endField k) (endGenericClosure k) (F.map g) x))
      = ((localFourierStalkScalars ℓ).map (G Y).hom).hom
          (((localFourierStalkScalars ℓ).map (map X Y g)).hom (θ X x)) :=
        congrArg (fun z => ((localFourierStalkScalars ℓ).map (G Y).hom).hom z) (hθn X Y g x)
    _ = ((localFourierStalkScalars ℓ).map (map X Y g ≫ (G Y).hom)).hom (θ X x) :=
        (map_hom_map_hom_apply (localFourierStalkScalars ℓ) (map X Y g) (G Y).hom
          (θ X x)).symm
    _ = ((localFourierStalkScalars ℓ).map ((G X).hom ≫
          localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I.map g)))).hom
            (θ X x) :=
        congrArg (fun f => ((localFourierStalkScalars ℓ).map f).hom (θ X x)) (hGn X Y g)
    _ = ((localFourierStalkScalars ℓ).map
          (localFourierStalkMap ℓ ψ φ S (localFourierLisseInputMap ℓ (I.map g)))).hom
            (((localFourierStalkScalars ℓ).map (G X).hom).hom (θ X x)) :=
        map_hom_map_hom_apply (localFourierStalkScalars ℓ) (G X).hom _ (θ X x)

end Assembly

/-- **Reduction of the phase at infinity of the transform at the origin to its inputs.** -/
theorem localFourierFiniteTargetPhaseReduction :
    LocalFourierFiniteTargetPhaseReductionStatement.{u, v, w} := by
  intro hFFVC hN1 hN2 hN3 k _ _ ℓ _ _ ψ _ S C _ K hK hzero
  have hF := hFFVC k ℓ ψ k (0 : k)
  obtain ⟨-, S', T, hS', hT, t, hcomp⟩ := hF
  have h₁ := hN1 k ℓ (-1)
  obtain ⟨θ₁, hθ₁, hn₁⟩ := h₁
  have h₄ := finiteFourierOriginChartStalk_natural hN2 hN3 k ℓ ψ S' hS' S C K hK
  obtain ⟨G₄, hG₄, hn₄⟩ := h₄
  refine isLocalFourierLisseLift_of_stalkIso ℓ ψ .infinityZero S
    (K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1))
    (K ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙ lineEndCohomologyFunctor k ℓ .zero (-1))
    (fun X => finiteTargetNearbyStalkCohomology ℓ (0 : k)
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (K.obj X)) (-1))
    _
    (fun X Y g => (DerivedCategory.homologyFunctor _ (-1)).map (finiteTargetNearbyStalkMap ℓ
      ((boundedConstructibleArithmeticFourier k ℓ ψ).map (K.map g))))
    (fun X => θ₁ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (K.obj X)))
    (fun X => hθ₁ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (K.obj X)))
    (fun X Y g x => hn₁ _ _ ((boundedConstructibleArithmeticFourier k ℓ ψ).map (K.map g)) x)
    (fun X => finiteTargetNearbyVanishingIso ℓ _ (hzero X) ≪≫
      finiteFourierOriginRestrictionIso ℓ ψ T (K.obj X) (t (K.obj X)) (hcomp (K.obj X)).2.2.1 ≪≫
      G₄ X)
    ?_ ?_
  · intro X σ
    exact comm_sq_iso_trans_three
      (finiteTargetNearbyVanishingIso_equivariant ℓ _ (hzero X) T hT σ)
      (finiteFourierOriginRestrictionIso_equivariant ℓ ψ S' T t (K.obj X) (hcomp (K.obj X)) σ)
      (hG₄ X σ)
  · intro X Y g
    exact comm_sq_iso_trans_three
      (finiteTargetNearbyVanishingIso_naturality ℓ _ (hzero X) T hT (hzero Y)
        ((boundedConstructibleArithmeticFourier k ℓ ψ).map (K.map g)))
      (finiteFourierOriginRestrictionIso_naturality ℓ ψ S' T t (hcomp (K.obj X))
        (hcomp (K.obj Y)) (K.map g))
      (hn₄ X Y g)

end Langlands.Henniart.Laumon
