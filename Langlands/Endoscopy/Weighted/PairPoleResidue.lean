import Langlands.Endoscopy.Weighted.PairPoleFrobenius

/-! # Leading residues of simple poles over the inertia fixed field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily.PairPositions.PoleParameter
open LocalGalois LocalGalois.Separable IsLocalRing GroupScheme.Descent.FiniteUnramified
open scoped ValuativeRel
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 9000

attribute [local instance] Facet.splitNormedField Facet.splitUltrametric Facet.splitComplete
  Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F
local notation "k₀" => IsLocalRing.ResidueField (fixedFieldIntegers F)
local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "φ" => positionFrobenius F

private theorem zero_iff (x : O) : residue (O) x = 0 ↔ 0 < ν ((x : L) : Ω) := by
  rw [← (fixedFieldResidueInclusion F).injective.eq_iff, map_zero,
    fixedFieldResidueInclusion_residue, residue_eq_zero_iff_addValuation]
  rfl

variable (z₀ : (inertiaFixedField F)ˣ) (hz : LocalField.algebraicExtensionAddValuation F
    (SeparableClosure F) (z₀.val : SeparableClosure F) = 1)

include hz in
theorem normalized_ord (s : PoleParameter F) : ν ((z₀ * s.unit).val : Ω) = 0 := by
  rw [Units.val_mul, IntermediateField.coe_mul, AddValuation.map_mul, hz, s.ord,
    ← WithTop.coe_one, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]

def normalized (s : PoleParameter F) : O :=
  ⟨(z₀ * s.unit).val, (mem_fixedFieldIntegers_iff_addValuation _).mpr
    (normalized_ord z₀ hz s).ge⟩

/-- Leading residue in the scale given by an element of valuation one. -/
def lead (s : PoleParameter F) : k₀ := residue (O) (normalized z₀ hz s)

theorem lead_ne_zero (s : PoleParameter F) : lead z₀ hz s ≠ 0 := by
  rw [lead, Ne, zero_iff]
  exact not_lt.mpr (normalized_ord z₀ hz s).le

include hz in
private theorem scaled_pos (x : L) : 0 < ν ((z₀.val * x : L) : Ω) ↔ 0 ≤ ν (x : Ω) := by
  rw [IntermediateField.coe_mul, AddValuation.map_mul, hz]
  by_cases hx : (x : Ω) = 0
  · simp [hx]
  obtain ⟨n, hn⟩ := exists_int_addValuation_of_mem_inertiaFixedField x.property hx
  rw [hn, ← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_zero,
    WithTop.coe_lt_coe, WithTop.coe_le_coe]
  exact_mod_cast (show (0 : ℤ) < 1 + n ↔ 0 ≤ n by omega)

theorem lead_eq_iff (s t : PoleParameter F) :
    lead z₀ hz s = lead z₀ hz t ↔ 0 ≤ ν ((t.unit.val - s.unit.val : L) : Ω) := by
  rw [lead, lead, eq_comm, ← sub_eq_zero, ← map_sub, zero_iff, ← scaled_pos z₀ hz]
  rw [mul_sub]
  rfl

theorem exists_lead {x : k₀} (hx : x ≠ 0) : ∃ s : PoleParameter F, lead z₀ hz s = x := by
  obtain ⟨y, rfl⟩ := residue_surjective x
  have hy : ν ((y : L) : Ω) = 0 := le_antisymm (not_lt.mp (mt (zero_iff y).mpr hx))
    ((mem_fixedFieldIntegers_iff_addValuation _).mp y.property)
  let u : (L)ˣ := Units.mk0 (y : L) (by
    intro e
    rw [e, IntermediateField.coe_zero, AddValuation.map_zero] at hy
    exact WithTop.top_ne_zero hy)
  have hu : ν ((z₀⁻¹ * u).val : Ω) = ((-1 : ℝ) : WithTop ℝ) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, IntermediateField.coe_mul,
      IntermediateField.coe_inv, AddValuation.map_mul, AddValuation.map_inv, hz,
      show ν (u.val : Ω) = 0 from hy, add_zero, ← WithTop.coe_one,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg]
  refine ⟨⟨z₀⁻¹ * u, hu⟩, congrArg (residue (O)) (Subtype.ext ?_)⟩
  change (z₀ * (z₀⁻¹ * u)).val = u.val
  rw [mul_inv_cancel_left]

/-- Change of pole parameter obtained by inverting the normalized coordinate. -/
def opposite (s : PoleParameter F) : PoleParameter F where
  unit := (z₀ * s.unit)⁻¹ * z₀⁻¹
  ord := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_inv,
      AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_inv,
      normalized_ord z₀ hz, hz, ← WithTop.coe_zero,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, neg_zero, WithTop.coe_zero, zero_add,
      ← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_neg]

theorem lead_opposite (s : PoleParameter F) : lead z₀ hz (opposite z₀ hz s) = (lead z₀ hz s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [lead, lead, ← map_mul, ← map_one (residue (O))]
  apply congrArg (residue (O))
  apply Subtype.ext
  change (z₀ * ((z₀ * s.unit)⁻¹ * z₀⁻¹)).val * (z₀ * s.unit).val = 1
  rw [← Units.val_mul, mul_comm z₀ ((z₀ * s.unit)⁻¹ * z₀⁻¹), mul_assoc _ z₀⁻¹ z₀,
    inv_mul_cancel, mul_one, inv_mul_cancel, Units.val_one]

theorem lead_transport (c : (L)ˣ) (hc : ν (c.val : Ω) = 0) :
    ∃ a : k₀, a ≠ 0 ∧ ∀ s : PoleParameter F,
      lead z₀ hz (s.transport (φ) c hc) = a * lead z₀ hz s ^ Nat.card 𝓀[F] := by
  let s₀ : PoleParameter F := ⟨z₀⁻¹, by
    rw [Units.val_inv_eq_inv_val, IntermediateField.coe_inv, AddValuation.map_inv, hz,
      ← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_neg]⟩
  refine ⟨lead z₀ hz (s₀.transport (φ) c hc), lead_ne_zero z₀ hz _, fun s => ?_⟩
  have hf : residue (O) (fixedFieldIntegerAut F (φ) (normalized z₀ hz s)) =
      lead z₀ hz s ^ Nat.card 𝓀[F] := (exists_fixedField_arithmeticFrobenius F).choose_spec.2 _
  rw [← hf, lead, lead, ← map_mul]
  apply congrArg (residue (O))
  apply Subtype.ext
  change z₀.val * (c.val * (φ) s.unit.val) =
    z₀.val * (c.val * (φ) (z₀⁻¹).val) * (φ) (z₀.val * s.unit.val)
  rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀]
  have hne := (map_ne_zero (φ)).mpr z₀.ne_zero
  field_simp

end Langlands.Endoscopy.Weighted.LocalLieFamily.PairPositions.PoleParameter
