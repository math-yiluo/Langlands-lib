import Langlands.Representation.RealReductive.CompactCartanCharacterDataStatement
import Langlands.Representation.RealReductive.CompactCartanExponentialStatement
import Langlands.Representation.RealReductive.CompactCartanRootNegationStatement
import Langlands.Representation.RealReductive.CompactCentreCartanCharacter
import Langlands.Representation.RealReductive.DiscreteSeriesParameter

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- The dominant positive system of a regular parameter on a compact Cartan is its root sign
system. -/
theorem RealReductiveGroup.positiveSystem_eq_positiveRootsOfForm
    (h𝔱 : R.IsCompactCartan 𝔱) (hData : CompactCartanCharacterDataStatement R)
    (hRoots : CompactCartanRootNegationStatement R) {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hReg : R.IsRegularParameter 𝔱 lam) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (hΔ : R.IsPositiveSystem 𝔱 Δ) (hDom : R.IsDominant 𝔱 Δ lam) :
    Δ = R.positiveRootsOfForm 𝔱 lam := by
  have hSub : Δ ⊆ R.positiveRootsOfForm 𝔱 lam := by
    intro α hα
    have hRoot := RealReductiveGroup.IsPositiveSystem.isRoot R 𝔱 hΔ hα
    exact ⟨hRoot, lt_of_le_of_ne (hDom α hα) (hReg α hRoot).symm⟩
  obtain ⟨X, hX, rfl⟩ := hΔ
  obtain ⟨Y, _, hY⟩ := (hData 𝔱 h𝔱).2.2.2.1 lam hReg
  refine hSub.antisymm ?_
  intro α hα
  by_contra hNot
  obtain ⟨hImaginary, hNegRoot⟩ := hRoots 𝔱 h𝔱 α hα.1
  have hImNe : (α X).im ≠ 0 := fun h => hX α hα.1 (Complex.ext (hImaginary X) h)
  have hImLe : (α X).im ≤ 0 := le_of_not_gt (fun h => hNot ⟨hα.1, h⟩)
  have hNeg : (-α) ∈ R.positiveRootsOf 𝔱 X := by
    refine ⟨hNegRoot, ?_⟩
    rw [LinearMap.neg_apply, Complex.neg_im]
    exact neg_pos.mpr (lt_of_le_of_ne hImLe hImNe)
  have hMinus := hSub hNeg
  rw [hY] at hα hMinus
  have hPos : 0 < (α Y).im := hα.2
  have hNegPos : 0 < ((-α) Y).im := hMinus.2
  rw [LinearMap.neg_apply, Complex.neg_im] at hNegPos
  exact (not_lt_of_ge (neg_nonpos.mpr hPos.le)) hNegPos

/-- The character witnessing a regular Harish-Chandra parameter has the shift determined
by that parameter's root signs. -/
theorem RealReductiveGroup.isAnalyticallyIntegral_sub_rho_positiveRootsOfForm
    (h𝔱 : R.IsCompactCartan 𝔱) (hData : CompactCartanCharacterDataStatement R)
    (hRoots : CompactCartanRootNegationStatement R) {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hReg : R.IsRegularParameter 𝔱 lam) (hHC : R.IsHarishChandraParameter 𝔱 lam) :
    R.IsAnalyticallyIntegral 𝔱 (lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)) := by
  obtain ⟨Δ, hΔ, hDom, hI⟩ := hHC
  rwa [R.positiveSystem_eq_positiveRootsOfForm h𝔱 hData hRoots hReg hΔ hDom] at hI

/-- A character of the compact Cartan is determined by its differential
when the Cartan exponential is surjective. -/
theorem RealReductiveGroup.cartanCharacter_eq_of_differentials
    (hExp : CompactCartanExponentialStatement R) (h𝔱 : R.IsCompactCartan 𝔱)
    {χ ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ} {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hχ : R.IsCharacterDifferential 𝔱 χ ν) (hξ : R.IsCharacterDifferential 𝔱 ξ ν) :
    χ = ξ := by
  apply MonoidHom.ext
  intro b
  obtain ⟨X, hX⟩ := hExp 𝔱 h𝔱 b
  exact Units.ext ((hχ X b hX.symm).trans (hξ X b hX.symm).symm)

namespace CompactCentreDerivedProduct.CartanData

variable {P : CompactCentreDerivedProduct R} (C : P.CartanData 𝔱)

local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra
local notation "B" => P.derivedGroup.compactCartanSubgroup C.cartan
local notation "T" => centreIdentityComponent G

/-- Restriction of the shifted character takes the shift for the derived
positive system. -/
theorem isCharacterDifferential_comp_sub_rho {lam : 𝔱 →ₗ[ℝ] ℂ}
    {ψ : R.compactCartanSubgroup 𝔱 →* ℂˣ}
    (hψ : R.IsCharacterDifferential 𝔱 ψ
      (lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam))) :
    let ν := lam.comp C.inclusion
    P.derivedGroup.IsCharacterDifferential C.cartan (ψ.comp C.cartanGroupInclusion)
      (ν - RealReductiveGroup.rho (P.derivedGroup.positiveRootsOfForm C.cartan ν)) := by
  have h := C.isCharacterDifferential_comp hψ
  rw [C.positiveRootsOfForm_eq_image lam,
    rho_image_comp_of_surjective _ C.projection_leftInverse.surjective] at h
  convert h using 1
  ext Y
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, C.projection_leftInverse Y]

/-- The shifted derived character and the restriction of the full shifted
character to the connected centre agree at common elements. -/
theorem shiftedCartanCharacter_agrees (hExp : CompactCartanExponentialStatement P.derivedGroup)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {ψ : R.compactCartanSubgroup 𝔱 →* ℂˣ}
    (hψ : R.IsCharacterDifferential 𝔱 ψ
      (lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)))
    {ξ : B →* ℂˣ}
    (hξ : P.derivedGroup.IsCharacterDifferential C.cartan ξ
      (lam.comp C.inclusion -
        RealReductiveGroup.rho (P.derivedGroup.positiveRootsOfForm C.cartan (lam.comp C.inclusion))))
    (d : B) (z : T) (hdz : ((d : commutator G) : G) = (z : G)) :
    ξ d = ψ (P.centreCartanInclusion 𝔱 z) := by
  have h := P.derivedGroup.cartanCharacter_eq_of_differentials hExp C.cartan_compact
    hξ (C.isCharacterDifferential_comp_sub_rho hψ)
  calc
    ξ d = ψ (C.cartanGroupInclusion d) := DFunLike.congr_fun h d
    _ = ψ (P.centreCartanInclusion 𝔱 z) := by
      congr 1
      apply Subtype.ext
      rw [C.cartanGroupInclusion_apply]
      exact hdz

end CompactCentreDerivedProduct.CartanData

end Langlands.RealReductive
