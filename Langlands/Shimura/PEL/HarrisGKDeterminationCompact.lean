import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Representation.Archimedean.CompactFiniteClosure

/-! # Compact finiteness and admissibility for a fixed Harris central character -/

noncomputable section

open Algebra NumberField Set
open scoped Classical TensorProduct InnerProductSpace Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.FiniteVectors

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "K∞" => D.archimedeanCentralizer C
local notation "K₀" => harrisCompactFactor D C

private def compactProjection : K∞ →* K₀ :=
  ((normOne σ).subtype.comp ((MonoidHom.snd _ _).comp (splitCentreEquiv σ).symm.toMonoidHom)).comp
    (K∞).subtype |>.codRestrict K₀ (normalized_mem_harrisCompactFactor D C)

private def compactInclusion : K₀ →* K∞ := Subgroup.inclusion inf_le_left

variable {D C} (P : RealRepresentation.{u,v,w,h} D C)
  {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ} (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ)

private def centralFactor (k : K∞) : Subgroup.center G := scalarCentral σ (scale σ k.val)

include hχ in
private theorem action_compactProjection (k : K∞) (x : P.Space) :
    P.action k.val x = (χ (centralFactor k) : ℂ) • P.action (compactProjection D C k).val x := by
  have h : (centralFactor k).val * (compactProjection D C k).val = k.val :=
    scalarPoint_mul_normalized σ k.val
  calc
    P.action k.val x = P.action ((centralFactor k).val * (compactProjection D C k).val) x :=
      congrArg (fun g : G => P.action g x) h.symm
    _ = P.action (centralFactor k).val (P.action (compactProjection D C k).val x) := by
      rw [map_mul, mul_apply_eq_comp]
    _ = _ := hχ (centralFactor k) _

include hχ in
/-- The compact factor and the Harris centralizer define the same finite vectors in a
representation with central character. -/
theorem isFiniteVector_harrisCompactFactor_iff (x : P.Space) :
    IsFiniteVector (normCompactRepresentation K₀ P.action) x ↔ x ∈ P.finitePart.toSubmodule := by
  let ρ := normCompactRepresentation K₀ P.action
  let fullAction := normCompactRepresentation K∞ P.action
  change FiniteDimensional ℂ (orbitSpan ρ x) ↔ FiniteDimensional ℂ (orbitSpan fullAction x)
  have he : orbitSpan ρ x = orbitSpan fullAction x := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact action_mem_orbitSpan fullAction (compactInclusion D C k) x
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change P.action k.val x ∈ orbitSpan ρ x
      rw [action_compactProjection P hχ]
      exact (orbitSpan ρ x).smul_mem _ (action_mem_orbitSpan ρ (compactProjection D C k) x)
  rw [he]

private def scalarCharacter (χ : Subgroup.center G →* ℂˣ) : K∞ →* ℂ where
  toFun k := (χ (centralFactor k) : ℂ)
  map_one' := by
    have hs : scale σ (1 : G) = 1 := scale_normOne σ (1 : normOne σ)
    have hz : centralFactor (C := C) (1 : K∞) = 1 := Subtype.ext (by
      change scalarPoint σ (scale σ 1) = 1
      rw [hs, map_one])
    rw [hz, map_one, Units.val_one]
  map_mul' k l := by
    have hz : centralFactor (k * l) = centralFactor k * centralFactor l := by
      apply Subtype.ext
      change scalarPoint σ (scale σ (k.val * l.val)) =
        scalarPoint σ (scale σ k.val) * scalarPoint σ (scale σ l.val)
      rw [scale_mul, map_mul]
    rw [hz, map_mul, Units.val_mul]

include hχ in
private theorem continuous_scalarCharacter : Continuous (scalarCharacter (D := D) (C := C) χ) := by
  let : Nontrivial P.Space := P.irreducible.1
  obtain ⟨v, hv⟩ := exists_ne (0 : P.Space)
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
  have hcont : Continuous fun k : K∞ => P.action (scalarPoint σ (scale σ k.val)) v :=
    P.continuous_action.comp (((continuous_scalarPoint σ).comp
      ((continuous_scale σ).comp continuous_subtype_val)).prodMk continuous_const)
  refine (((continuous_const (y := v)).inner hcont).div_const ⟪v, v⟫_ℂ).congr fun k => ?_
  have h : P.action (scalarPoint σ (scale σ k.val)) v = scalarCharacter χ k • v :=
    hχ (centralFactor k) _
  rw [h, inner_smul_right, mul_div_cancel_right₀ _ hvv]

variable [Module.Finite ℚ A]

private def extendCompactType {m : ℕ} (a : K₀ →* Matrix (Fin m) (Fin m) ℂ)
    (χ : Subgroup.center G →* ℂˣ) : K∞ →* Matrix (Fin m) (Fin m) ℂ where
  toFun k := scalarCharacter χ k • a (compactProjection D C k)
  map_one' := by simp
  map_mul' i j := by
    simp only [map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (scalarCharacter χ i)]

include hχ in
/-- A compact type extends to the Harris centralizer by the fixed central character.
The space of equivariant maps from that extended type therefore bounds its compact multiplicity. -/
theorem isAdmissible_harrisCompactFactor : Langlands.Archimedean.IsAdmissible P.action K₀ := by
  intro m a ha
  let fullType := extendCompactType (D := D) (C := C) a χ
  have hproj : Continuous (compactProjection D C) :=
    (continuous_subtype_val.comp ((continuous_normalized σ).comp continuous_subtype_val)).subtype_mk _
  have hfullType : Continuous fullType := (continuous_scalarCharacter P hχ).smul (ha.comp hproj)
  let W := intertwiners P.action K∞ m fullType
  let : FiniteDimensional ℂ W := P.admissible m fullType hfullType
  let L : intertwiners P.action K₀ m a →ₗ[ℂ] W :=
    { toFun := fun T => ⟨T.val, fun k v => by
        change T.val ((scalarCharacter χ k • a (compactProjection D C k)) *ᵥ v) = P.action k.val (T.val v)
        rw [Matrix.smul_mulVec, map_smul]
        have ht := T.prop (compactProjection D C k) v
        change T.val (a (compactProjection D C k) *ᵥ v) =
          P.action (compactProjection D C k).val (T.val v) at ht
        rw [ht, action_compactProjection P hχ]
        rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective L fun _ _ h => Subtype.ext (congrArg (fun t : W => t.val) h)

end Langlands.Shimura.KottwitzReal
