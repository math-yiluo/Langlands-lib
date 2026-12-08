import Langlands.Correspondence.Laumon.LocalFourierOriginStalkMap
import Langlands.Correspondence.Laumon.LocalFourierOriginNaturalityLemmas
import Langlands.Tactic.OpaqueExpand

/-!
# Naturality of the map of stalks at the origin

`localFourierOriginStalkMapOf_naturality`: the map `localFourierOriginStalkMapOf` of stalks at the
origin of the chart at `∞'` intertwines the degree `-1` stalk map of a map `M` of global vanishing
cycles with the degree `1` stalk map of a map `N` of local vanishing cycles, when the comparisons
`Θ₁, Θ₂` intertwine the pullback of `M` with the shift of `N` after pullback to the point.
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

section Abstract

/-- The naturality of the map of degree `-1` stalks induced by `e ≫ Lpt(Θ)`, the stalk shift `p`
and the degree shift `sI`, from the naturality of `Θ` after `Lpt`. The category instances are
implicit arguments, so that they are taken from the functors. -/
theorem stalkMap_naturality_pointwise {𝒳 𝒮 𝒱 𝒲 𝒬 ℋ : Type*} {_ : Category 𝒳} {_ : Category 𝒮}
    {_ : Category 𝒱} {_ : Category 𝒲} {_ : Category 𝒬} {_ : Category ℋ} {_ : HasShift 𝒮 ℤ}
    {_ : HasShift 𝒬 ℤ}
    (Lx : 𝒳 ⥤ 𝒱) (Lsp : 𝒳 ⥤ 𝒮) (Lpt : 𝒮 ⥤ 𝒱) (e : Lx ≅ Lsp ⋙ Lpt) (P₁ : 𝒱 ⥤ 𝒲) (P₂ : 𝒲 ⥤ 𝒬)
    (Hm1 H1 : 𝒬 ⥤ ℋ) (sI : shiftFunctor 𝒬 (2 : ℤ) ⋙ Hm1 ≅ H1)
    {X₁ X₂ : 𝒳} (M : X₁ ⟶ X₂) {Z₁ Z₂ : 𝒮} (N : Z₁ ⟶ Z₂)
    (Θ₁ : Lsp.obj X₁ ⟶ Z₁⟦(2 : ℤ)⟧) (Θ₂ : Lsp.obj X₂ ⟶ Z₂⟦(2 : ℤ)⟧)
    (hΘ : Lpt.map (Lsp.map M ≫ Θ₂) = Lpt.map (Θ₁ ≫ N⟦(2 : ℤ)⟧'))
    (p₁ : P₂.obj (P₁.obj (Lpt.obj (Z₁⟦(2 : ℤ)⟧))) ⟶ (P₂.obj (P₁.obj (Lpt.obj Z₁))) ⟦(2 : ℤ)⟧)
    (p₂ : P₂.obj (P₁.obj (Lpt.obj (Z₂⟦(2 : ℤ)⟧))) ⟶ (P₂.obj (P₁.obj (Lpt.obj Z₂))) ⟦(2 : ℤ)⟧)
    (hp : P₂.map (P₁.map (Lpt.map (N⟦(2 : ℤ)⟧'))) ≫ p₂ =
      p₁ ≫ (P₂.map (P₁.map (Lpt.map N))) ⟦(2 : ℤ)⟧') :
    Hm1.map (P₂.map (P₁.map (Lx.map M))) ≫
        (Hm1.map (P₂.map (P₁.map (e.hom.app X₂ ≫ Lpt.map Θ₂))) ≫ Hm1.map p₂ ≫ sI.hom.app _) =
      (Hm1.map (P₂.map (P₁.map (e.hom.app X₁ ≫ Lpt.map Θ₁))) ≫ Hm1.map p₁ ≫ sI.hom.app _) ≫
        H1.map (P₂.map (P₁.map (Lpt.map N))) := by
  have h1 : Lx.map M ≫ e.hom.app X₂ ≫ Lpt.map Θ₂ =
      (e.hom.app X₁ ≫ Lpt.map Θ₁) ≫ Lpt.map (N⟦(2 : ℤ)⟧') := by
    have hn : Lx.map M ≫ e.hom.app X₂ = e.hom.app X₁ ≫ Lpt.map (Lsp.map M) :=
      e.hom.naturality M
    rw [reassoc_of% hn, ← Functor.map_comp, hΘ, Functor.map_comp, Category.assoc]
  have h3 : P₂.map (P₁.map (Lx.map M)) ≫ P₂.map (P₁.map (e.hom.app X₂ ≫ Lpt.map Θ₂)) ≫ p₂ =
      P₂.map (P₁.map (e.hom.app X₁ ≫ Lpt.map Θ₁)) ≫ p₁ ≫
        (P₂.map (P₁.map (Lpt.map N))) ⟦(2 : ℤ)⟧' := by
    have h := congrArg (fun f => P₂.map (P₁.map f) ≫ p₂) h1
    simp only [Functor.map_comp, Category.assoc] at h ⊢
    rw [h, hp]
  have h2 := sI.hom.naturality (P₂.map (P₁.map (Lpt.map N)))
  simp only [Functor.comp_map] at h2
  have h4 := congrArg (fun f => Hm1.map f ≫ sI.hom.app (P₂.obj (P₁.obj (Lpt.obj Z₂)))) h3
  simp only [Functor.map_comp, Category.assoc] at h4 ⊢
  rw [h4, h2]

end Abstract

/-- Additivity of the coefficient sections, as a local instance found at every coefficient
sheaf. -/
local instance (priority := high) additive_coefficientSections
    (Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ'] [IsCommMonObj Λ']
    (X : Scheme.{u}) : (condensedRingCoefficientSections Λ' X).Additive := inferInstance

/-- K-injective resolutions over `Spec ℤ`, as a local instance found at every coefficient
sheaf. -/
local instance (priority := high) hasKInjectiveResolutions_specZ
    (Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ'] [IsCommMonObj Λ'] :
    Abelian.HasKInjectiveResolutions (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology specZ) Ab.{u + 1}) (condensedRingObj Λ' specZ)) := inferInstance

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
/-- The map `localFourierOriginStalkMapOf` is natural: if `Θ₁, Θ₂` intertwine the pullback of a
map `M` of global vanishing cycles with the shift of a map `N` of local vanishing cycles after
pullback to the closed point `localFourierStrictPoint k`, then the maps of stalks intertwine the
degree `-1` stalk map of `M` with the degree `1` stalk map of `N`. -/
theorem localFourierOriginStalkMapOf_naturality
    {K₁ K₂ : Dᵇc((fourierLine k).left)⟦Λ⟧} {V₁ V₂ : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)}
    (M : localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K₁ ⟶
      localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K₂)
    (N : localFourierVanishingCycles ℓ ψ .zeroInfinity (localFourierInput ℓ V₁) ⟶
      localFourierVanishingCycles ℓ ψ .zeroInfinity (localFourierInput ℓ V₂))
    (Θ₁ : (𝐬𝐩).obj (localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K₁) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
        ((𝐓𝐊).obj (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V₁)))) ⟦(2 : ℤ)⟧)
    (Θ₂ : (𝐬𝐩).obj (localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K₂) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
        ((𝐓𝐊).obj (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V₂)))) ⟦(2 : ℤ)⟧)
    (hΘ : L((localFourierStrictPoint k)^*⟦Λ⟧).map ((𝐬𝐩).map M ≫ Θ₂) =
      L((localFourierStrictPoint k)^*⟦Λ⟧).map (Θ₁ ≫ N ⟦(2 : ℤ)⟧')) :
    (DerivedCategory.homologyFunctor _ (-1)).map (pointComplexMap Λ
        (L((localFourierGlobalStrictPoint k .zeroInfinity)^*⟦Λ⟧).map M)) ≫
        localFourierOriginStalkMapOf ℓ ψ K₂ V₂ Θ₂ =
      localFourierOriginStalkMapOf ℓ ψ K₁ V₁ Θ₁ ≫
        (DerivedCategory.homologyFunctor _ 1).map (pointComplexMap Λ
          (L((localFourierStrictPoint k)^*⟦Λ⟧).map N)) := by
  have hp := pointStalkShiftIso_naturality Λ (localFourierChart k) N (localFourierStrictPoint k) 2
  have key := stalkMap_naturality_pointwise
    L((localFourierGlobalStrictPoint k .zeroInfinity)^*⟦Λ⟧) 𝐬𝐩 L((localFourierStrictPoint k)^*⟦Λ⟧)
    (leftDerivedUpperStarCompOfEq Λ (localFourierStrictPoint_comp k .zeroInfinity))
    R((toSpecZ (Spec (.of (strictResidueRing k))))_*⟦Λ⟧)
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
    (DerivedCategory.homologyFunctor (ModuleCat (MonObj.Γ Λ)) (-1))
    (DerivedCategory.homologyFunctor (ModuleCat (MonObj.Γ Λ)) 1)
    ((DerivedCategory.homologyFunctor (ModuleCat (MonObj.Γ Λ)) 0).shiftIso (2 : ℤ) (-1) 1
      (by norm_num)) M N Θ₁ Θ₂ (by opaque_cast [] hΘ)
    (pointStalkShiftIso Λ (localFourierChart k) _ (localFourierStrictPoint k) 2).hom
    (pointStalkShiftIso Λ (localFourierChart k) _ (localFourierStrictPoint k) 2).hom
    (by opaque_cast [pointStalkComplex, pointComplexMap] hp)
  unfold localFourierOriginStalkMapOf
  opaque_cast [pointStalkComplex, pointComplexMap, pointStalkCohomology, localFourierZeroInfinity,
    localFourierStalk, localFourierVanishingCycles, localFourierKernel, localFourierTraitKernel] key

end Naturality

end Langlands.Henniart.Laumon
