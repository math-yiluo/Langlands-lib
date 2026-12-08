import Langlands.Correspondence.Laumon.LocalFourierOriginStalkNaturality

/-!
# Naturality of the comparison of stalks at the origin

`localFourierOriginStalkMap_naturality`: the comparison of stalks at the origin
`localFourierOriginStalkMap` is natural in `(K, V, q)`, provided the chart comparisons
`localFourierChartComparison` for `(K₁, q₁)` and `(K₂, q₂)` intertwine a map `M` of global
vanishing cycles with the map of local vanishing cycles induced by `v : V₁ ⟶ V₂` after pullback to
the closed point `localFourierStrictPoint k`.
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
  (ψ : AddChar k (PadicAlgCl ℓ))

set_option quotPrecheck false

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "𝐬𝐩" => L((strictChartSpecialMap (endStrictRingHom k)
  (localFourierGlobalChartMap k .zeroInfinity) (localFourierGlobalChartMap_comp k .zeroInfinity))^*⟦Λ⟧)
local notation "𝐬𝐦" => L((strictChartMap (endStrictRingHom k)
  (localFourierGlobalChartMap k .zeroInfinity) (localFourierGlobalChartMap_comp k .zeroInfinity))^*⟦Λ⟧)
local notation "𝐩𝐠" => L((strictChartProjection (endStrictRingHom k)
  (LocalFourierPhase.globalChart k .zeroInfinity))^*⟦Λ⟧)
local notation "𝐩𝐥" => L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧)
local notation "𝚿𝐥" => (traitNearbyModel (endStrictRingHom k) (localFourierChart k)).nearbyCycles Λ
local notation "𝐆𝐊" => localFourierGlobalKernelFunctor ℓ ψ .zeroInfinity
local notation "𝐓𝐊" => localFourierTraitKernel ℓ ψ .zeroInfinity
local notation "𝐒𝐑" => localFourierSourceRestriction ℓ .zeroInfinity
local notation "DΛT₀" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab) (condensedRingObj Λ (endTrait k .zero)))

set_option maxHeartbeats 400000 in
/-- **The comparison of stalks at the origin is natural** in `(K, V, q)`: let `M` be a map of
global vanishing cycles and `v : V₁ ⟶ V₂` a map of inputs such that the chart comparisons for
`(K₁, q₁)` and `(K₂, q₂)` intertwine `M` with the map of local vanishing cycles induced by `v`
after pullback to the closed point. Then the map of degree `-1` global stalks induced by `M`,
followed by the comparison for `(K₂, V₂)`, is the comparison for `(K₁, V₁)` followed by the map of
local Fourier stalks induced by `v`. -/
theorem localFourierOriginStalkMap_naturality (T : LocalFourierSystem k)
    (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    {K₁ K₂ : Dᵇc((fourierLine k).left)⟦Λ⟧} {V₁ V₂ : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)}
    (M : localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K₁ ⟶
      localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K₂)
    (v : localFourierInput ℓ V₁ ⟶ localFourierInput ℓ V₂)
    (q₁ : ((𝐒𝐑).obj K₁) ⟦(-1 : ℤ)⟧ ⟶
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V₁))
    (q₂ : ((𝐒𝐑).obj K₂) ⟦(-1 : ℤ)⟧ ⟶
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V₂))
    (t₁ : LocalFourierChartExchange ℓ ψ .zeroInfinity K₁)
    (t₂ : LocalFourierChartExchange ℓ ψ .zeroInfinity K₂)
    (θ₁ : chartVanishingCycles Λ (localFourierChart k)
        ((localFourierLocalStrictKernel ℓ ψ .zeroInfinity V₁) ⟦(2 : ℤ)⟧) ⟶
      (chartVanishingCycles Λ (localFourierChart k)
        (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V₁)) ⟦(2 : ℤ)⟧)
    (θ₂ : chartVanishingCycles Λ (localFourierChart k)
        ((localFourierLocalStrictKernel ℓ ψ .zeroInfinity V₂) ⟦(2 : ℤ)⟧) ⟶
      (chartVanishingCycles Λ (localFourierChart k)
        (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V₂)) ⟦(2 : ℤ)⟧)
    (hchart : L((localFourierStrictPoint k)^*⟦Λ⟧).map ((𝐬𝐩).map M ≫
        localFourierChartComparison ℓ ψ .zeroInfinity T bc K₂ q₂ t₂ θ₂) =
      L((localFourierStrictPoint k)^*⟦Λ⟧).map
        (localFourierChartComparison ℓ ψ .zeroInfinity T bc K₁ q₁ t₁ θ₁ ≫
          (T.1.map Λ ((𝐩𝐥).map ((localFourierKernel ℓ ψ .zeroInfinity).map v))) ⟦(2 : ℤ)⟧')) :
    (DerivedCategory.homologyFunctor _ (-1)).map (pointComplexMap Λ
        (L((localFourierGlobalStrictPoint k .zeroInfinity)^*⟦Λ⟧).map M)) ≫
        localFourierOriginStalkMap ℓ ψ T bc K₂ V₂ q₂ t₂ θ₂ =
      localFourierOriginStalkMap ℓ ψ T bc K₁ V₁ q₁ t₁ θ₁ ≫
        localFourierStalkMap ℓ ψ .zeroInfinity T v := by
  have key := localFourierOriginStalkMapOf_naturality ℓ ψ M
    (T.1.map Λ ((𝐩𝐥).map ((localFourierKernel ℓ ψ .zeroInfinity).map v)))
    (localFourierChartComparison ℓ ψ .zeroInfinity T bc K₁ q₁ t₁ θ₁)
    (localFourierChartComparison ℓ ψ .zeroInfinity T bc K₂ q₂ t₂ θ₂)
    (by opaque_cast [localFourierVanishingCycles, localFourierKernel, localFourierTraitKernel,
      localFourierLocalStrictKernel, vanishingCycles, strictChartPullback] hchart)
  unfold localFourierOriginStalkMap
  opaque_cast [pointStalkComplex, pointComplexMap, pointStalkCohomology, localFourierZeroInfinity,
    localFourierStalk, localFourierStalkMap, localFourierVanishingCycles, localFourierKernel,
    localFourierTraitKernel, localFourierLocalStrictKernel, vanishingCycles, strictChartPullback] key

end Naturality

end Langlands.Henniart.Laumon
