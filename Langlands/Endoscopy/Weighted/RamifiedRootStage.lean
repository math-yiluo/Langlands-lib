import Langlands.Endoscopy.Weighted.UnramifiedCoordinates
import Langlands.Endoscopy.Weighted.RootPairSquare

/-! # Finite splitting fields with a root of order one half -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open ValuativeRel LocalField LocalGalois LocalGalois.Separable ClassFieldTheory.Local
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

/-- A finite extension whose inertia acts through the sign of a root value.
The valuation of that value is measured with the base normalization. -/
structure RamifiedRootStage (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  K : IntermediateField F (SeparableClosure F)
  [finite : FiniteDimensional F K]
  root : SeparableClosure F
  mem : root ∈ K
  half : algebraicExtensionAddValuation F (SeparableClosure F) root = ((1/2 : ℝ) : WithTop ℝ)
  square : root ^ 2 ∈ inertiaFixedField F
  fixed : ∀ τ ∈ separableInertia F, τ root = root → τ ∈ K.fixingSubgroup

namespace RamifiedRootStage
attribute [instance] finite
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Q : RamifiedRootStage F)
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

instance valuation : ValuativeRel Q.K := FiniteExtension.valuativeRel F Q.K
instance topology : TopologicalSpace Q.K :=
  letI := FiniteExtension.normedField F Q.K
  inferInstance
instance localField : IsNonarchimedeanLocalField Q.K := FiniteExtension.isLocalField F Q.K
instance valuativeExtension : ValuativeExtension F Q.K := spectralFiniteExtension_valuativeExtension F Q.K

theorem integral_iff (x : Q.K) : 0 ≤ ν (x : Ω) ↔ x ∈ 𝒪[Q.K] := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  rw [← mem_sepClosureIntegers_iff_addValuation]
  change spectralNorm F Ω (Q.K.val x) ≤ 1 ↔ _
  rw [spectralNorm, minpoly.algHom_eq Q.K.val Q.K.val.injective, ← spectralNorm]
  let : (spectralValuation F Q.K).Compatible := Valuation.Compatible.ofValuation _
  change spectralValuation F Q.K x ≤ 1 ↔ ValuativeRel.valuation Q.K x ≤ 1
  exact (spectralValuation F Q.K).vle_one_iff.symm.trans (ValuativeRel.valuation Q.K).vle_one_iff

theorem sign {τ : Gal(Ω/F)} (hτ : τ ∈ separableInertia F) :
    τ Q.root = Q.root ∨ τ Q.root = -Q.root := by
  have he := (mem_inertiaFixedField_iff F _).mp Q.square τ hτ
  rw [map_pow] at he
  exact sq_eq_sq_iff_eq_or_eq_neg.mp he

open private ToralPoint.one_le_of_inertia from Langlands.Endoscopy.Weighted.TransverseOrders

theorem moved : ∃ τ ∈ separableInertia F, τ Q.root ≠ Q.root := by
  by_contra! hn
  have h := ToralPoint.one_le_of_inertia ((mem_inertiaFixedField_iff F _).mpr hn)
    (by rw [Q.half]; norm_num)
  rw [Q.half, ← WithTop.coe_one, WithTop.coe_le_coe] at h
  norm_num at h

theorem norm_mem {τ : Gal(Ω/F)} (hτ : τ ∈ separableInertia F) (hn : τ Q.root ≠ Q.root)
    {x : Ω} (hx : x ∈ Q.K) : x * τ x ∈ inertiaFixedField F := by
  have ht := (Q.sign hτ).resolve_left hn
  apply (mem_inertiaFixedField_iff F _).mpr
  intro σ hσ
  rw [map_mul]
  rcases Q.sign hσ with he | he
  · have hc : τ⁻¹ * (σ * τ) ∈ Q.K.fixingSubgroup := by
      apply Q.fixed _ (mul_mem (inv_mem hτ) (mul_mem hσ hτ))
      change τ.symm (σ (τ Q.root)) = Q.root
      rw [ht, map_neg, he, ← ht, τ.symm_apply_apply]
    have hv := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hc x hx
    have hw : τ.symm (σ (τ x)) = x := hv
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).mp (Q.fixed σ hσ he) x hx,
      (τ.symm_apply_eq.mp hw)]
  · have hc : τ⁻¹ * σ ∈ Q.K.fixingSubgroup := by
      apply Q.fixed _ (mul_mem (inv_mem hτ) hσ)
      change τ.symm (σ Q.root) = Q.root
      rw [he, ← ht, τ.symm_apply_apply]
    have hv : τ.symm (σ x) = x := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hc x hx
    have hd : σ * τ ∈ Q.K.fixingSubgroup := by
      apply Q.fixed _ (mul_mem hσ hτ)
      change σ (τ Q.root) = Q.root
      rw [ht, map_neg, he, neg_neg]
    have hw : σ (τ x) = x := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hd x hx
    rw [τ.symm_apply_eq.mp hv, hw, mul_comm]

theorem half_le {x : Ω} (hx : x ∈ Q.K) (hp : 0 < ν x) : ((1/2 : ℝ) : WithTop ℝ) ≤ ν x := by
  obtain ⟨τ, hτ, hn⟩ := Q.moved
  have h : 0 < ν (x * τ x) := by
    rw [AddValuation.map_mul, algebraicExtensionAddValuation_invariant]
    exact hp.trans_le (le_add_of_nonneg_right hp.le)
  have hb := ToralPoint.one_le_of_inertia (Q.norm_mem hτ hn hx) h
  rw [AddValuation.map_mul, algebraicExtensionAddValuation_invariant] at hb
  cases hval : ν x using WithTop.recTopCoe with
  | top => exact le_top
  | coe a =>
    rw [hval, ← WithTop.coe_add, ← WithTop.coe_one, WithTop.coe_le_coe] at hb
    rw [WithTop.coe_le_coe]
    linarith

private theorem ord_le_iff {x y : Q.K} (hx : x ≠ 0) (hy : y ≠ 0) :
    FML.ord Q.K x ≤ FML.ord Q.K y ↔ ν (x : Ω) ≤ ν (y : Ω) := by
  have h := Q.integral_iff (x⁻¹ * y)
  change (0 ≤ ν ((x : Ω)⁻¹ * (y : Ω))) ↔ _ at h
  rw [← FML.ord_nonneg_iff_mem_integer, FML.ord_mul, AddValuation.map_mul,
    AddValuation.map_inv, AddValuation.map_inv] at h
  have hx' : (x : Ω) ≠ 0 := Q.K.val.injective.ne hx
  have hy' : (y : Ω) ≠ 0 := Q.K.val.injective.ne hy
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ((ν).ne_top_iff.mpr hx')
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ((ν).ne_top_iff.mpr hy')
  rw [← ha, ← hb, FML.ord_of_ne_zero _ hx, FML.ord_of_ne_zero _ hy] at h ⊢
  simpa only [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, WithTop.coe_nonneg, WithTop.coe_le_coe,
    neg_add_eq_sub, sub_nonneg] using h.symm

theorem uniformizer_half : ν ((LocalField.uniformizer Q.K : Q.K) : Ω) = ((1/2 : ℝ) : WithTop ℝ) := by
  let z : Q.K := ⟨Q.root, Q.mem⟩
  have hz : z ≠ 0 := by
    intro he
    have h : ν (z : Ω) = ((1/2 : ℝ) : WithTop ℝ) := Q.half
    rw [he, IntermediateField.coe_zero, AddValuation.map_zero] at h
    exact WithTop.top_ne_coe h
  have hp (x : Q.K) (hx : x ≠ 0) : 0 < FML.ord Q.K x ↔ 0 < ν (x : Ω) := by
    simpa using not_congr (Q.ord_le_iff hx (one_ne_zero : (1 : Q.K) ≠ 0))
  have hπ := uniformizer_ne_zero Q.K
  refine le_antisymm ?_ (Q.half_le (LocalField.uniformizer Q.K).property
    ((hp _ hπ).mp (by rw [ord_uniformizer]; exact zero_lt_one)))
  rw [← Q.half]
  apply (Q.ord_le_iff hπ hz).mp
  have h := (hp _ hz).mpr (by change 0 < ν Q.root; rw [Q.half]; norm_num)
  rw [ord_uniformizer, FML.ord_of_ne_zero _ hz, ← WithTop.coe_one, WithTop.coe_le_coe]
  rw [FML.ord_of_ne_zero _ hz, ← WithTop.coe_zero, WithTop.coe_lt_coe] at h
  exact h

theorem integral_div_uniformizer {d : Ω} (hd : ((1/2 : ℝ) : WithTop ℝ) ≤ ν d) :
    0 ≤ ν (((LocalField.uniformizer Q.K : Q.K) : Ω)⁻¹ * d) := by
  rw [AddValuation.map_mul, AddValuation.map_inv, Q.uniformizer_half]
  apply le_trans _ (add_le_add_right hd _)
  rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]

theorem ord_of_one {x : F} (hx : FML.ord F x = 1) : FML.ord Q.K (algebraMap F Q.K x) = 2 := by
  have h₀ : x ≠ 0 := (FML.ord_ne_top_iff F).mp (by rw [hx]; simp)
  have hu := mul_ne_zero (uniformizer_ne_zero Q.K) (uniformizer_ne_zero Q.K)
  have hv : ν ((algebraMap F Q.K x : Q.K) : Ω) =
      ν ((LocalField.uniformizer Q.K * LocalField.uniformizer Q.K : Q.K) : Ω) := by
    change ν (algebraMap F Ω x) = ν (((LocalField.uniformizer Q.K : Q.K) : Ω) * (LocalField.uniformizer Q.K : Q.K))
    rw [algebraicExtensionAddValuation_base_of_ord_eq F Ω (n := 1) hx,
      AddValuation.map_mul, Q.uniformizer_half, ← WithTop.coe_add]
    norm_num
  have hx' := (map_ne_zero (algebraMap F Q.K)).mpr h₀
  have h := le_antisymm ((Q.ord_le_iff hx' hu).mpr hv.le) ((Q.ord_le_iff hu hx').mpr hv.ge)
  rw [h, FML.ord_mul, ord_uniformizer, one_add_one_eq_two]

end RamifiedRootStage
end Langlands.Endoscopy.Weighted
