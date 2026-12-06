import Langlands.Correspondence.Laumon.LocalFourierOriginNaturalityLemmas

/-!
# Naturality of the strict kernel identification

`localFourierStrictKernelIso_naturality`: for a phase `φ`, the identification
`localFourierStrictKernelIso` of the pulled-back global strict kernel with the shifted strict local
kernel is natural in the input `K` and the map `d` of shifted source restrictions.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Naturality

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

set_option quotPrecheck false

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "𝐬𝐦" => L((strictChartMap (endStrictRingHom k)
  (localFourierGlobalChartMap k φ) (localFourierGlobalChartMap_comp k φ))^*⟦Λ⟧)
local notation "𝐩𝐠" => L((strictChartProjection (endStrictRingHom k)
  (LocalFourierPhase.globalChart k φ))^*⟦Λ⟧)
local notation "𝐩𝐥" => L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧)
local notation "𝐆𝐊" => localFourierGlobalKernelFunctor ℓ ψ φ
local notation "𝐓𝐊" => localFourierTraitKernel ℓ ψ φ
local notation "𝐒𝐑" => localFourierSourceRestriction ℓ φ
local notation "DΛT₀" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab) (condensedRingObj Λ (endTrait k .zero)))

set_option maxHeartbeats 400000 in
/-- The strict kernel identification `localFourierStrictKernelIso` is natural in `(K, d)`: for
`g : K₁ ⟶ K₂` and `y : Y₁ ⟶ Y₂` with `g|_T[-1] ≫ d₂ = d₁ ≫ y`, the pullback of the global
strict kernel map of `g` followed by the identification for `d₂` is the identification for `d₁`
followed by the shifted strict local kernel map of `y`. -/
theorem localFourierStrictKernelIso_naturality
    (bc : LocalFourierKernelIdentification ℓ ψ φ)
    {K₁ K₂ : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K₁ ⟶ K₂) {Y₁ Y₂ : DΛT₀} (y : Y₁ ⟶ Y₂)
    (d₁ : ((𝐒𝐑).obj K₁) ⟦(-1 : ℤ)⟧ ⟶ Y₁) (d₂ : ((𝐒𝐑).obj K₂) ⟦(-1 : ℤ)⟧ ⟶ Y₂)
    (hd : ((𝐒𝐑).map g) ⟦(-1 : ℤ)⟧' ≫ d₂ = d₁ ≫ y) :
    (𝐬𝐦).map ((𝐩𝐠).map ((𝐆𝐊).map g)) ≫ localFourierStrictKernelIso ℓ ψ φ bc K₂ d₂ =
      localFourierStrictKernelIso ℓ ψ φ bc K₁ d₁ ≫ ((𝐩𝐥).map ((𝐓𝐊).map y)) ⟦(2 : ℤ)⟧' := by
  unfold localFourierStrictKernelIso
  exact comp₄_naturality
    ((leftDerivedUpperStarCompOfEq Λ (strictChartMap_projection (endStrictRingHom k)
      (localFourierGlobalChartMap k φ) (localFourierGlobalChartMap_comp k φ))).inv.naturality _)
    ((leftDerivedUpperStarComp Λ (strictChartProjection (endStrictRingHom k) (localFourierChart k))
      (localFourierGlobalChartMap k φ)).hom.naturality _)
    (kernelIdentification_square (𝐆𝐊 ⋙ L((localFourierGlobalChartMap k φ)^*⟦Λ⟧))
      𝐒𝐑 (shiftFunctor _ (-1 : ℤ)) 𝐓𝐊 (shiftFunctor _ (2 : ℤ)) 𝐩𝐥 bc.hom g y d₁ d₂ hd)
    (Functor.commShiftIso_hom_naturality _ _ _)

end Naturality

end Langlands.Henniart.Laumon
