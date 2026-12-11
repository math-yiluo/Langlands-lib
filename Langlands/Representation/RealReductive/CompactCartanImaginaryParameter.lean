import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof
import Langlands.Representation.RealReductive.CompactCartanIntegralShift
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.EllipticCartanRootCharacter
import Langlands.Representation.RealReductive.EllipticCartanStructure

/-! # Imaginary parameters on a compact Cartan -/

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [ConnectedSpace G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

/-- In a connected group, the compact Cartan subgroup is homeomorphic to the
corresponding Cartan subgroup in the zero group. -/
def compactCartanHomeomorphCartan (h𝔱 : R.IsCompactCartan 𝔱) :
    R.compactCartanSubgroup 𝔱 ≃ₜ R.cartanSubgroup 𝔱 where
  toFun := R.compactCartanToCartan h𝔱
  invFun b :=
    ⟨b.val.val, R.mem_compactCartanSubgroup.mpr
      ⟨by rw [connectedComponentOfOne_eq_top]; trivial, R.mem_cartanSubgroup.mp b.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  continuous_toFun := R.continuous_compactCartanToCartan h𝔱
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- In a connected group, the centralizer of a compact Cartan is compact. -/
theorem compactSpace_compactCartanSubgroup (h𝔱 : R.IsCompactCartan 𝔱) :
    CompactSpace (R.compactCartanSubgroup 𝔱) := by
  let _ := R.compactSpace_cartanSubgroup_of_isEllipticCartan R.isInnerType_of_connectedSpace
    h𝔱.isEllipticCartan
  let e := (R.compactCartanHomeomorphCartan h𝔱).symm
  exact e.surjective.compactSpace e.continuous

/-- The differential of a continuous character of a compact Cartan takes imaginary values. -/
theorem re_eq_zero_of_isAnalyticallyIntegral (h𝔱 : R.IsCompactCartan 𝔱)
    {ν : 𝔱 →ₗ[ℝ] ℂ} (hν : R.IsAnalyticallyIntegral 𝔱 ν) (X : 𝔱) : (ν X).re = 0 := by
  obtain ⟨ξ, hξ, hdiff⟩ := hν
  let _ := R.compactSpace_compactCartanSubgroup h𝔱
  let b : R.compactCartanSubgroup 𝔱 := ⟨R.exp (X : R.lieAlgebra),
    (compactCartanCharacterData R 𝔱 h𝔱).1 X⟩
  have hn := Langlands.norm_eq_one_of_compact_quotient ξ hξ ⊥
    (by intro n hn; have he : n = 1 := hn; simp [he]) b
  rw [hdiff X b rfl, Complex.norm_exp, ← Real.exp_zero] at hn
  exact Real.exp_injective hn

/-- An analytically integral shifted compact Cartan parameter is imaginary. -/
theorem re_eq_zero_of_isAnalyticallyIntegral_sub_rho (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hlam : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) (X : 𝔱) : (lam X).re = 0 := by
  have hshift := R.re_eq_zero_of_isAnalyticallyIntegral h𝔱 hlam X
  have htwo := R.re_eq_zero_of_isAnalyticallyIntegral h𝔱
    (R.isAnalyticallyIntegral_two_rho h𝔱 hΔ) X
  simp only [two_nsmul, LinearMap.add_apply, Complex.add_re] at htwo
  simp only [LinearMap.sub_apply, Complex.sub_re] at hshift
  linarith

end Langlands.RealReductive.RealReductiveGroup
