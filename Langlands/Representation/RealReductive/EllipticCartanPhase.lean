import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Mathlib.Analysis.Complex.Circle

/-! # Compactness and root characters of an elliptic Cartan -/

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- Every element of the elliptic Cartan subgroup of `⁰G` lies in the maximal compact subgroup. -/
theorem cartanSubgroup_eq_cartanCompactPart_of_isEllipticCartan (hR : R.IsInnerType)
    (h𝔥 : R.IsEllipticCartan 𝔥) : R.cartanSubgroup 𝔥 = R.cartanCompactPart 𝔥 := by
  apply le_antisymm ?_ inf_le_left
  intro g hg
  refine ⟨hg, ?_⟩
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar h𝔥.1
  obtain ⟨⟨t, X⟩, htX⟩ := e.surjective (⟨g, hg⟩ : R.cartanSubgroup 𝔥)
  have hX : (X : R.lieAlgebra) ∈ R.lieSplitComponent := by
    rw [← inf_pSpace_eq_lieSplitComponent h𝔥]
    exact ⟨X.property.1, X.property.2.1⟩
  have hX_zero : (X : R.lieAlgebra) = 0 :=
    R.eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup hR hX X.property.2.2
  have hg_eq : ((g : R.zeroGroup) : G) = ((t : R.zeroGroup) : G) := by
    simpa only [htX, hX_zero, R.exp_zero, mul_one] using he t X
  change (g : G) ∈ R.maximalCompact
  rw [hg_eq]
  exact t.property.2

/-- An elliptic Cartan subgroup of `⁰G` is compact. -/
theorem isCompact_cartanSubgroup_of_isEllipticCartan (hR : R.IsInnerType)
    (h𝔥 : R.IsEllipticCartan 𝔥) : IsCompact (R.cartanSubgroup 𝔥 : Set R.zeroGroup) := by
  rw [cartanSubgroup_eq_cartanCompactPart_of_isEllipticCartan hR h𝔥]
  exact R.isCompact_cartanCompactPart 𝔥

/-- Root characters of an elliptic Cartan subgroup take values of norm one. -/
theorem norm_cartanRootCharacter_eq_one_of_isEllipticCartan (hR : R.IsInnerType)
    (h𝔥 : R.IsEllipticCartan 𝔥) (α : 𝔥 →ₗ[ℝ] ℂ) (g : R.cartanSubgroup 𝔥) :
    ‖(R.cartanRootCharacter 𝔥 α g : ℂ)‖ = 1 := by
  let χ := R.cartanRootCharacter 𝔥 α
  let : CompactSpace (R.cartanSubgroup 𝔥) :=
    isCompact_iff_compactSpace.mp (isCompact_cartanSubgroup_of_isEllipticCartan hR h𝔥)
  have hχ : Continuous fun x => ‖(χ x : ℂ)‖ :=
    (Units.continuous_val.comp (R.continuous_cartanRootCharacter 𝔥 α)).norm
  obtain ⟨M, hM⟩ := (isCompact_range hχ).bddAbove
  have hle (x : R.cartanSubgroup 𝔥) : ‖(χ x : ℂ)‖ ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
    have hb := hM (Set.mem_range_self (x ^ n))
    rw [map_pow, Units.val_pow_eq_pow_val, Complex.norm_pow] at hb
    exact hn.not_ge hb
  have hprod : ‖(χ g : ℂ)‖ * ‖(χ g⁻¹ : ℂ)‖ = 1 := by
    rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, norm_one]
  change ‖(χ g : ℂ)‖ = 1
  refine le_antisymm (hle g) ?_
  calc
    1 = ‖(χ g : ℂ)‖ * ‖(χ g⁻¹ : ℂ)‖ := hprod.symm
    _ ≤ ‖(χ g : ℂ)‖ * 1 := mul_le_mul_of_nonneg_left (hle g⁻¹) (norm_nonneg _)
    _ = ‖(χ g : ℂ)‖ := mul_one _

/-- The determinant root character of an elliptic Cartan, with values in the unit circle. -/
noncomputable def cartanRootCharacterCircle (hR : R.IsInnerType) (h𝔥 : R.IsEllipticCartan 𝔥)
    (α : 𝔥 →ₗ[ℝ] ℂ) : R.cartanSubgroup 𝔥 →* Circle where
  toFun g := ⟨R.cartanRootCharacter 𝔥 α g,
    mem_sphere_zero_iff_norm.mpr (norm_cartanRootCharacter_eq_one_of_isEllipticCartan hR h𝔥 α g)⟩
  map_one' := Circle.ext (by
    change (↑(R.cartanRootCharacter 𝔥 α 1) : ℂ) = 1
    rw [map_one, Units.val_one])
  map_mul' g h := Circle.ext (by
    change (R.cartanRootCharacter 𝔥 α (g * h) : ℂ) =
      (R.cartanRootCharacter 𝔥 α g : ℂ) * (R.cartanRootCharacter 𝔥 α h : ℂ)
    rw [map_mul, Units.val_mul])

@[simp]
theorem coe_cartanRootCharacterCircle (hR : R.IsInnerType) (h𝔥 : R.IsEllipticCartan 𝔥)
    (α : 𝔥 →ₗ[ℝ] ℂ) (g : R.cartanSubgroup 𝔥) :
    (cartanRootCharacterCircle hR h𝔥 α g : ℂ) = R.cartanRootCharacter 𝔥 α g := rfl

end Langlands.RealReductive.RealReductiveGroup
