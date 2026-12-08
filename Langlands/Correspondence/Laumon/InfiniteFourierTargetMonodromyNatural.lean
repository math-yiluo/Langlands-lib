import Langlands.Correspondence.Laumon.FiniteTargetOriginMonodromyProof
import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftInputs

/-!
# The generic monodromy at `∞'` of a Fourier transform is its nearby stalk, naturally

Proof of `InfiniteFourierTargetMonodromyNaturalStatement` (module
`LocalFourierOriginPhaseLiftInputs`): the identification `infiniteFourierTargetMonodromyEquiv`
(module `InfiniteFourierTargetMonodromy`) of the generic monodromy at `∞'` of `𝓕ψ(K)` with the
stalk at the closed point of the nearby cycles on the trait at `∞'` is natural in `K`
(SGA 7 XIII (2.1.4); Laumon 1987, (2.3.3.1) (iii)).

Both sides are parametrized by the morphisms on the geometric generic fibre
(`InfiniteFourierGenericSections`). A morphism `g : K ⟶ K'` acts on these by composition
(`infiniteFourierGenericMap`). The module proves that both parametrizations carry this action to
the maps induced by `g`: on the monodromy side through the naturality of the generic restriction
isomorphism (`infiniteFourierGenericRestrictionIso_naturality`) and of the homology isomorphism
(`infiniteFourierEndHomologyIso_naturality`), and on the stalk side through the naturality of the
nearby stalk maps.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Paste

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]

/-- Pasting two commutative squares side by side. -/
theorem comp_comp_eq_of_squares {A₁ A₂ B₁ B₂ C₁ C₂ : 𝒞} {f₁ : A₁ ⟶ A₂} {f₂ : B₁ ⟶ B₂}
    {f₃ : C₁ ⟶ C₂} {a₁ : A₁ ⟶ B₁} {a₂ : A₂ ⟶ B₂} {b₁ : B₁ ⟶ C₁} {b₂ : B₂ ⟶ C₂}
    (h₁ : f₁ ≫ a₂ = a₁ ≫ f₂) (h₂ : f₂ ≫ b₂ = b₁ ≫ f₃) :
    f₁ ≫ a₂ ≫ b₂ = (a₁ ≫ b₁) ≫ f₃ := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

/-- Pasting a commutative square with the image under a functor `F` of a second square. -/
theorem comp_map_comp_eq_of_squares (F : 𝒞 ⥤ 𝒟) {A₁ A₂ : 𝒟} {B₁ B₂ C₁ C₂ : 𝒞}
    {f₁ : A₁ ⟶ A₂} {f₂ : B₁ ⟶ B₂} {f₃ : C₁ ⟶ C₂} {a₁ : A₁ ⟶ F.obj B₁} {a₂ : A₂ ⟶ F.obj B₂}
    {b₁ : B₁ ⟶ C₁} {b₂ : B₂ ⟶ C₂}
    (h₁ : f₁ ≫ a₂ = a₁ ≫ F.map f₂) (h₂ : f₂ ≫ b₂ = b₁ ≫ f₃) :
    f₁ ≫ a₂ ≫ F.map b₂ = (a₁ ≫ F.map b₁) ≫ F.map f₃ := by
  rw [reassoc_of% h₁, ← F.map_comp, h₂, F.map_comp, Category.assoc]

end Paste

section Fourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ
local notation "ι₀" => endStrictRingHom k
local notation "f₀" => (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "M₀" => traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "x₀" => finiteFourierTargetPoint k
local notation "j₀" => fourierStrictGenericPoint k
local notation "g∞" => fourierStrictTargetMap (infiniteFourierTargetTrait k)
local notation "γ∞" => infiniteFourierGenericToLine k
local notation "𝐂" => compactifiedArithmeticFourier ℓ ψ
local notation "𝐅" => boundedConstructibleArithmeticFourier k ℓ ψ
local notation "𝐔" => boundedConstructibleUpperStarCompatibility Λℓ ℓ (fourierDualChart k)
local notation "𝐄" => extendedFourierKernelRestrictionIso k ℓ ψ

variable {K K' : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}

/-- The restriction to the dual chart of the compactified transform is the arithmetic transform,
naturally in the input. -/
theorem dualChartFourierIso_naturality (g : K ⟶ K') :
    L(((fourierDualChart k).left)^*⟦Λℓ⟧).map ((boundedConstructible _).ι.map ((𝐂).map g)) ≫
        (𝐔).inv.app ((𝐂).obj K') ≫ (boundedConstructible _).ι.map ((𝐄).hom.app K') =
      ((𝐔).inv.app ((𝐂).obj K) ≫ (boundedConstructible _).ι.map ((𝐄).hom.app K)) ≫
        (boundedConstructible _).ι.map ((𝐅).map g) :=
  comp_map_comp_eq_of_squares (boundedConstructible _).ι ((𝐔).inv.naturality ((𝐂).map g))
    ((𝐄).hom.naturality g)

/-- **Naturality of the generic restriction.** `infiniteFourierGenericRestrictionIso` carries the
map of geometric generic restrictions of the compactified transforms to that of the arithmetic
transforms. -/
theorem infiniteFourierGenericRestrictionIso_naturality (g : K ⟶ K') :
    L((j₀)^*⟦Λℓ⟧).map (L((g∞)^*⟦Λℓ⟧).map ((boundedConstructible _).ι.map ((𝐂).map g))) ≫
        (infiniteFourierGenericRestrictionIso ℓ ψ K').hom =
      (infiniteFourierGenericRestrictionIso ℓ ψ K).hom ≫
        L((γ∞)^*⟦Λℓ⟧).map ((boundedConstructible _).ι.map ((𝐅).map g)) := by
  have h₁ := (leftDerivedUpperStarCompOfEq Λℓ (infiniteFourierGenericToLine_comp k).symm).inv.naturality
    ((boundedConstructible _).ι.map ((𝐂).map g))
  have h₂ := (leftDerivedUpperStarComp Λℓ (γ∞) (fourierDualChart k).left).hom.naturality
    ((boundedConstructible _).ι.map ((𝐂).map g))
  have h₃ := comp_map_comp_eq_of_squares L((γ∞)^*⟦Λℓ⟧) h₂ (dualChartFourierIso_naturality ℓ ψ g)
  have h := comp_comp_eq_of_squares h₁ h₃
  delta infiniteFourierGenericRestrictionIso
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp,
    boundedConstructibleUpperStarCompatibility, extendedFourierKernelRestrictionIso] h

/-- **Naturality of `strictGenericToFourierHom`.** Composing a morphism on `Spec Ω_s` with the
map of restrictions of the compactified transforms corresponds to composing its image with the
map of restrictions of the arithmetic transforms. -/
theorem strictGenericToFourierHom_comp_map (g : K ⟶ K') (n : ℤ)
    (u : schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n ⟶
      L((j₀ ≫ g∞)^*⟦Λℓ⟧).obj ((𝐂).obj K).obj) :
    strictGenericToFourierHom ℓ ψ K' n
        (u ≫ L((j₀ ≫ g∞)^*⟦Λℓ⟧).map ((boundedConstructible _).ι.map ((𝐂).map g))) =
      strictGenericToFourierHom ℓ ψ K n u ≫
        L((γ∞)^*⟦Λℓ⟧).map ((boundedConstructible _).ι.map ((𝐅).map g)) := by
  have h := comp_comp_comp_eq_of_squares u _ _ _ _ _ _ _
    ((leftDerivedUpperStarCompOfEq Λℓ (rfl : j₀ ≫ g∞ = j₀ ≫ g∞)).hom.naturality
      ((boundedConstructible _).ι.map ((𝐂).map g)))
    (infiniteFourierGenericRestrictionIso_naturality ℓ ψ g)
  delta strictGenericToFourierHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    infiniteFourierGenericRestrictionIso] h

/-- `infiniteFourierEndHomologyIso` is natural in the input. -/
theorem infiniteFourierEndHomologyIso_naturality (g : K ⟶ K') (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).map
        (L((puncturedEndToLine k .infinity)^*⟦Λℓ⟧).map ((boundedConstructible _).ι.map ((𝐅).map g))) ≫
        (infiniteFourierEndHomologyIso ℓ ψ K' n).hom =
      (infiniteFourierEndHomologyIso ℓ ψ K n).hom ≫
        (adicSheafEquivCondensedMod ℓ (Spec (.of (endField k)))).functor.map
          ((lineEndCohomologyFunctor k ℓ .dualInfinity n).map ((𝐅).map g)).hom :=
  homologyUpperStarAdicIso_naturality (puncturedEndToLine k .infinity) n
    ((boundedConstructible _).ι.map ((𝐅).map g))
    ((adicSheafEquivCondensedMod ℓ (fourierLine k).left).inverse.map
      ((DerivedCategory.homologyFunctor _ n).map ((boundedConstructible _).ι.map ((𝐅).map g))))
    _ _ ((adicSheafEquivCondensedMod ℓ (fourierLine k).left).counitIso.inv.naturality
      ((DerivedCategory.homologyFunctor _ n).map ((boundedConstructible _).ι.map ((𝐅).map g))))

/-- **Naturality of `infiniteFourierMonodromyHom`.** Composing with the map of restrictions of
the arithmetic transforms corresponds to the stalk map of `(𝓗ⁿ 𝓕ψ(g))|η'_∞'`. -/
theorem infiniteFourierMonodromyHom_comp_map (g : K ⟶ K') (n : ℤ)
    (u : schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n ⟶
      L((γ∞)^*⟦Λℓ⟧).obj ((𝐅).obj K).obj) :
    infiniteFourierMonodromyHom ℓ ψ K' n
        (u ≫ L((γ∞)^*⟦Λℓ⟧).map ((boundedConstructible _).ι.map ((𝐅).map g))) =
      lisseStalkMap ℓ (endField k) (endGenericClosure k)
        ((lineEndCohomologyFunctor k ℓ .dualInfinity n).map ((𝐅).map g))
        (infiniteFourierMonodromyHom ℓ ψ K n u) :=
  fieldBaseChangeMonodromyHom_comp_map ℓ (endField k) (endGenericClosure k)
    (puncturedEndToLine k .infinity) (specFieldMap_comp_puncturedEndToLine_infinity k)
    ((boundedConstructible _).ι.map ((𝐅).map g))
    ((lineEndCohomologyFunctor k ℓ .dualInfinity n).map ((𝐅).map g)) n
    (infiniteFourierEndHomologyIso ℓ ψ K n) (infiniteFourierEndHomologyIso ℓ ψ K' n)
    (infiniteFourierEndHomologyIso_naturality ℓ ψ g n) u

/-- The action of `g : K ⟶ K'` on the morphisms on the geometric generic fibre: composition with
`Lε^* B(g)^nr`, for `B(g)` the map of trait restrictions of the compactified transforms. -/
def infiniteFourierGenericMap (g : K ⟶ K') (n : ℤ) (w : InfiniteFourierGenericSections ℓ ψ K n) :
    InfiniteFourierGenericSections ℓ ψ K' n :=
  w ≫ L(((M₀).ε)^*⟦Λℓ⟧).map
    (L((strictChartProjection ι₀ f₀)^*⟦Λℓ⟧).map (infiniteFourierTargetComplexMap ℓ ψ g))

/-- **Naturality of the generic monodromy.** `infiniteFourierGenericMonodromyHom` carries the
action of `g` on the geometric generic fibre to the stalk map of `(𝓗ⁿ 𝓕ψ(g))|η'_∞'`. -/
theorem infiniteFourierGenericMonodromyHom_comp_map (g : K ⟶ K') (n : ℤ)
    (w : InfiniteFourierGenericSections ℓ ψ K n) :
    infiniteFourierGenericMonodromyHom ℓ ψ K' n (infiniteFourierGenericMap ℓ ψ g n w) =
      lisseStalkMap ℓ (endField k) (endGenericClosure k)
        ((lineEndCohomologyFunctor k ℓ .dualInfinity n).map ((𝐅).map g))
        (infiniteFourierGenericMonodromyHom ℓ ψ K n w) := by
  have h₁ := genericToStrictGenericHom_comp_map Λℓ (infiniteFourierTargetTrait k)
    ((boundedConstructible _).ι.map ((𝐂).map g)) n w
  have h₂ := strictGenericToFourierHom_comp_map ℓ ψ g n
    (genericToStrictGenericHom Λℓ (infiniteFourierTargetTrait k) ((𝐂).obj K).obj n w)
  have h₃ := infiniteFourierMonodromyHom_comp_map ℓ ψ g n (strictGenericToFourierHom ℓ ψ K n
    (genericToStrictGenericHom Λℓ (infiniteFourierTargetTrait k) ((𝐂).obj K).obj n w))
  have h := (congrArg (infiniteFourierMonodromyHom ℓ ψ K' n)
    ((congrArg (strictGenericToFourierHom ℓ ψ K' n) h₁).trans h₂)).trans h₃
  clear h₁ h₂ h₃
  delta infiniteFourierGenericMonodromyHom infiniteFourierGenericMap
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    infiniteFourierMonodromyHom, strictGenericToFourierHom, genericToStrictGenericHom] h

/-- **Naturality of the nearby stalk.** `infiniteFourierGenericStalkHom` carries the action of `g`
on the geometric generic fibre to the map of nearby stalks induced by `g`. -/
theorem infiniteFourierGenericStalkHom_comp_map (g : K ⟶ K') (n : ℤ)
    (w : InfiniteFourierGenericSections ℓ ψ K n) :
    infiniteFourierGenericStalkHom ℓ ψ K' n (infiniteFourierGenericMap ℓ ψ g n w) =
      ((localFourierStalkScalars ℓ).map ((DerivedCategory.homologyFunctor _ n).map
        (pointComplexMap Λℓ (L((x₀)^*⟦Λℓ⟧).map (((M₀).nearbyCycles Λℓ).map
          (L((strictChartProjection ι₀ f₀)^*⟦Λℓ⟧).map
            (infiniteFourierTargetComplexMap ℓ ψ g))))))).hom
        (infiniteFourierGenericStalkHom ℓ ψ K n w) := by
  have h₁ := genericToNearbyStalkHom_natural Λℓ f₀ x₀ n (infiniteFourierTargetComplexMap ℓ ψ g) w
  have h := ((congrArg (pointSectionsHomEquiv Λℓ n
      (L((x₀)^*⟦Λℓ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K'))).symm h₁).trans
    (pointSectionsHomEquiv_symm_comp Λℓ n _ _)).trans
    (localFourierStalkScalars_map_hom_apply ℓ _ _).symm
  clear h₁
  delta infiniteFourierGenericStalkHom infiniteFourierGenericMap
  exact_opaque_unfolding [InfiniteFourierGenericSections, infiniteFourierTargetComplex,
      infiniteFourierTargetComplexMap, infiniteFourierTargetNearbyCycles, chartNearbyCycles,
      strictChartPullback, pointComplexMap, pointStalkCohomology, pointStalkComplex,
      localFourierStalkScalars, schemeSectionsUnit]
    [CategoryTheory.Functor.leftDerivedFunctor, CategoryTheory.Functor.rightDerivedFunctor,
      DerivedCategory.homologyFunctor, genericToNearbyStalkHom, pointSectionsHomEquiv,
      AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles] h

/-- **Naturality of the identification.** `infiniteFourierTargetMonodromyEquiv` carries the stalk
map of `(𝓗ⁿ 𝓕ψ(g))|η'_∞'` on the generic monodromy to the map of nearby stalks induced by `g`. -/
theorem infiniteFourierTargetMonodromyEquiv_natural (g : K ⟶ K') (n : ℤ)
    (x : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
      (infinityEndLisseSheaf k ℓ ((𝐅).obj K) n)) :
    infiniteFourierTargetMonodromyEquiv ℓ ψ K' n (lisseStalkMap ℓ (endField k) (endGenericClosure k)
        ((lineEndCohomologyFunctor k ℓ .dualInfinity n).map ((𝐅).map g)) x) =
      ((localFourierStalkScalars ℓ).map ((DerivedCategory.homologyFunctor _ n).map
        (pointComplexMap Λℓ (L((x₀)^*⟦Λℓ⟧).map (((M₀).nearbyCycles Λℓ).map
          (L((strictChartProjection ι₀ f₀)^*⟦Λℓ⟧).map
            (infiniteFourierTargetComplexMap ℓ ψ g))))))).hom
        (infiniteFourierTargetMonodromyEquiv ℓ ψ K n x) :=
  linearEquivOfBijectivePair_natural _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (infiniteFourierGenericMap ℓ ψ g n) _ _ (infiniteFourierGenericMonodromyHom_comp_map ℓ ψ g n)
    (infiniteFourierGenericStalkHom_comp_map ℓ ψ g n) x

end Fourier

/-- **The generic monodromy at `∞'` of a Fourier transform is its nearby stalk, naturally in the
input** (SGA 7 XIII (2.1.4); Laumon 1987, (2.3.3.1) (iii)). -/
theorem infiniteFourierTargetMonodromyNatural :
    InfiniteFourierTargetMonodromyNaturalStatement.{u} := by
  intro k _ _ ℓ _ _ ψ n
  exact ⟨fun K => infiniteFourierTargetMonodromyEquiv ℓ ψ K n,
    fun K => isLocalFourierStalkIdentification_infiniteFourierTargetMonodromyEquiv ℓ ψ K n,
    fun K K' g x => infiniteFourierTargetMonodromyEquiv_natural ℓ ψ g n x⟩

end Langlands.Henniart.Laumon
