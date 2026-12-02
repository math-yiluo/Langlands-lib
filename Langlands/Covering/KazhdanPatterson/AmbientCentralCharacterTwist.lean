import Langlands.Covering.KazhdanPatterson.AmbientPowerLevi
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly
import Langlands.Representation.CommutatorTwistModel
import Langlands.Representation.Induction.Definitions
import Langlands.Representation.Parabolic.LeviCenterRestriction

/-! # Extending ambient central characters by determinant twists -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe uF uA

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- The determinant-power condition on each block implies the condition on the whole matrix. -/
theorem powerLeviPreimage_le_determinantPowerPreimage :
    powerLeviPreimage B e σ ≤ determinantPowerPreimage σ e := by
  rintro x ⟨g, hg⟩
  change determinant (projection σ x) ∈ (powMonoidHom (α := Fˣ) e).range
  rw [← hg, blockPowerEmbedding, MonoidHom.comp_apply, determinant_leviEmbedding_eq_prod]
  exact Subgroup.prod_mem _ (fun i _ => (g i).property)

variable (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hr : 0 < r) (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ e = a)

include hσ hr hskew he hexp hrad in
/-- A central element with determinant an `e`-th power projects to a scalar with
scalar entry an `e`-th power. -/
theorem exists_scalar_power_of_mem_center_of_det {x : σ.Extension}
    (hx : x ∈ Subgroup.center σ.Extension) (hdet : x ∈ determinantPowerPreimage σ e) :
    ∃ a b : Fˣ, x.right = scalar a ∧ b ^ e = a := by
  obtain ⟨a, ha, b, hb⟩ :=
    (cover_mem_center_iff_scalar_power σ H c hσ hr hskew e he hexp hrad x).mp hx
  let P := (powMonoidHom (α := Fˣ) e).range
  change determinant x.right ∈ P at hdet
  rw [ha, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hdet
  have h₁ : a ^ ((r : ℤ) * (2 * c + 1)) ∈ P := by
    rw [zpow_mul, zpow_natCast]
    exact P.zpow_mem hdet _
  have h₂ : a ^ ((r : ℤ) - 1 + 2 * r * c) ∈ P := ⟨b, hb⟩
  have h := P.div_mem h₁ h₂
  rw [div_eq_mul_inv, ← zpow_sub, show (r : ℤ) * (2 * c + 1) - (r - 1 + 2 * r * c) = 1 by ring,
    zpow_one] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨a, w, ha, hw⟩

include hσ hr hskew he hexp hrad in
/-- Intersecting with the ambient centre gives the same subgroup for the blockwise and
whole-matrix determinant-power conditions. -/
theorem center_inf_powerLeviPreimage :
    Subgroup.center σ.Extension ⊓ powerLeviPreimage B e σ =
      Subgroup.center σ.Extension ⊓ determinantPowerPreimage σ e := by
  refine le_antisymm (inf_le_inf_left _ (powerLeviPreimage_le_determinantPowerPreimage B e σ)) ?_
  intro x hx
  obtain ⟨a, b, ha, hb⟩ :=
    exists_scalar_power_of_mem_center_of_det e σ H c hσ hr hskew he hexp hrad hx.1 hx.2
  let P := (powMonoidHom (α := Fˣ) e).range
  have hp : a ∈ P := ⟨b, hb⟩
  let g : BlockPowerLevi B e F := fun i => ⟨scalar a, by
    change determinant (scalar a : GeneralLinear (B.size i) F) ∈ P
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    exact P.pow_mem hp _⟩
  refine ⟨hx.1, ⟨g, ?_⟩⟩
  exact (B.leviEmbedding_diagonalScalar F a).trans ha.symm

section Topology

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (D : LocalSplitData (projection σ))

/-- The determinant-power preimage is open in the local covering topology. -/
noncomputable def determinantPowerPreimageOpenSubgroup :
    letI : TopologicalSpace σ.Extension := D.topology
    OpenSubgroup σ.Extension :=
  letI : TopologicalSpace σ.Extension := D.topology
  (determinantPowerOpenSubgroup e he r).comap (projection σ) D.continuous_projection

include hσ hr hskew he hexp hrad in
/-- An ambient central character trivial on the determinant-power Levi extends to a smooth
character trivial on the full determinant-power preimage. -/
theorem exists_smoothCharacter_extend_center_of_powerLevi
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (hω : ∀ z : Subgroup.center σ.Extension, (z : σ.Extension) ∈ powerLeviPreimage B e σ → ω z = 1) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ χ : Induction.SmoothCharacter ℂ σ.Extension,
      (∀ z : Subgroup.center σ.Extension, χ.toMonoidHom z = ω z) ∧
      ∀ x ∈ determinantPowerPreimage σ e, χ.toMonoidHom x = 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let d : σ.Extension →* Fˣ := determinant.comp (projection σ)
  have hc (x y : σ.Extension) : x * y * x⁻¹ * y⁻¹ ∈ determinantPowerPreimage σ e := by
    change d (x * y * x⁻¹ * y⁻¹) ∈ (powMonoidHom (α := Fˣ) e).range
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (d x) (d y),
      mul_inv_cancel_right, mul_inv_cancel]
    exact Subgroup.one_mem _
  obtain ⟨χ, hχ, hpow⟩ := CommutatorTwistModel.exists_extend_character (E := ℂ)
    (determinantPowerPreimage σ e) (Subgroup.center σ.Extension) hc ω (fun z hz => by
      apply hω z
      have hz' : z.val ∈ Subgroup.center σ.Extension ⊓ determinantPowerPreimage σ e := ⟨z.property, hz⟩
      rw [← center_inf_powerLeviPreimage B e σ H c hσ hr hskew he hexp hrad] at hz'
      exact hz'.2)
  have ho : IsOpen (χ.ker : Set σ.Extension) :=
    χ.ker.isOpen_of_openSubgroup (U := determinantPowerPreimageOpenSubgroup e σ he D)
      (fun x hx => MonoidHom.mem_ker.mpr (hpow x hx))
  exact ⟨⟨χ, ho⟩, hχ, hpow⟩

end Topology
end Langlands.KazhdanPatterson
