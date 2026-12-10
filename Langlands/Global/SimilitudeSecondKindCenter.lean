import Langlands.Algebra.CentralSimple.UnitaryEmbeddingFixedField
import Langlands.Global.SimilitudeNormMultiplier
import Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement
import Mathlib.RingTheory.SimpleRing.Field

/-! # The center and fixed field of a rational involution of the second kind -/

noncomputable section

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
open Langlands.GroupScheme.SU3Root

variable {B : Type} [Ring B] [Algebra ℚ B]

/-- The center of a rational algebra, with its scalar embedding. -/
abbrev RationalCenter (B : Type) [Ring B] : Type := Subring.center B

scoped instance rationalCenterField [IsSimpleRing B] : Field (RationalCenter B) :=
  (IsSimpleRing.isField_center B).toField

scoped instance rationalCenterRatAlgebra : Algebra ℚ (RationalCenter B) :=
  (Subalgebra.center ℚ B).algebra

scoped instance rationalCenterTower : IsScalarTower ℚ (RationalCenter B) B :=
  IsScalarTower.of_algebraMap_eq' rfl

scoped instance rationalCenterIsCentral : Algebra.IsCentral (RationalCenter B) B :=
  ⟨fun x hx => Algebra.mem_bot.mpr ⟨⟨x, hx⟩, rfl⟩⟩

variable (σ : AlgebraInvolution ℚ B)

theorem apply_mem_center {z : B} (hz : z ∈ Subring.center B) : σ z ∈ Subring.center B := by
  rw [Subring.mem_center_iff] at hz ⊢
  intro b
  have h := congrArg σ (hz (σ b))
  simpa only [apply_mul, apply_apply] using h.symm

/-- Restrict the involution to the commutative center. -/
def centerRestriction : AlgebraInvolution ℚ (RationalCenter B) where
  linear :=
    { toFun z := ⟨σ z, σ.apply_mem_center z.2⟩
      map_add' x y := Subtype.ext (σ.apply_add x y)
      map_smul' r x := Subtype.ext (σ.apply_smul r x) }
  map_one := Subtype.ext σ.apply_one
  map_mul a b := Subtype.ext (σ.apply_mul a b)
  involutive a := Subtype.ext (σ.apply_apply a)

@[simp] theorem centerRestriction_val (z : RationalCenter B) :
    (σ.centerRestriction z : B) = σ z := rfl

private theorem eq_of_linear_eq {A : Type} [Ring A] [Algebra ℚ A]
    {τ τ' : AlgebraInvolution ℚ A} (h : τ.linear = τ'.linear) : τ = τ' := by
  cases τ
  cases τ'
  cases h
  rfl

/-- Conjugation by a unit is trivial on the center, so twisting preserves the restriction. -/
theorem centerRestriction_hermitianTwist (h : Bˣ) (hh : σ (h : B) = h) :
    (σ.hermitianTwist h hh).centerRestriction = σ.centerRestriction := by
  apply eq_of_linear_eq
  ext z
  have hc := Subring.mem_center_iff.mp (σ.apply_mem_center z.2) (h : B)
  rw [centerRestriction_val, centerRestriction_val, hermitianTwist_apply,
    mul_assoc, ← hc, ← mul_assoc, Units.inv_mul, one_mul]

variable [IsSimpleRing B]

/-- The subfield of the center fixed by the involution. -/
def rationalFixedCenter : IntermediateField ℚ (RationalCenter B) :=
  unitaryEmbeddingFixedField (asFirstKind σ.centerRestriction)

theorem mem_rationalFixedCenter (z : RationalCenter B) :
    z ∈ σ.rationalFixedCenter ↔ σ (z : B) = z := by
  rw [rationalFixedCenter, mem_unitaryEmbeddingFixedField]
  exact Subtype.ext_iff

@[simp] theorem rationalFixedCenter_hermitianTwist (h : Bˣ) (hh : σ (h : B) = h) :
    (σ.hermitianTwist h hh).rationalFixedCenter = σ.rationalFixedCenter := by
  simp only [rationalFixedCenter, centerRestriction_hermitianTwist]

scoped instance rationalFixedCenterAlgebra : Algebra σ.rationalFixedCenter B :=
  Algebra.compHom B (algebraMap σ.rationalFixedCenter (RationalCenter B))

scoped instance rationalFixedCenterTower : IsScalarTower σ.rationalFixedCenter (RationalCenter B) B :=
  IsScalarTower.of_algebraMap_eq' rfl

scoped instance rationalFixedCenterRatTower : IsScalarTower ℚ σ.rationalFixedCenter B :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap ℚ B r = algebraMap (RationalCenter B) B
      (algebraMap σ.rationalFixedCenter (RationalCenter B) (algebraMap ℚ σ.rationalFixedCenter r))
    rw [← IsScalarTower.algebraMap_apply ℚ σ.rationalFixedCenter (RationalCenter B),
      ← IsScalarTower.algebraMap_apply ℚ (RationalCenter B) B]

/-- The involution regarded as linear over the fixed field of the center. -/
def overRationalFixedCenter : AlgebraInvolution σ.rationalFixedCenter B where
  linear :=
    { toFun := σ
      map_add' := σ.apply_add
      map_smul' r a := by
        have hr := (σ.mem_rationalFixedCenter r.1).mp r.2
        change σ ((r.1 : B) * a) = (r.1 : B) * σ a
        rw [σ.apply_mul, hr]
        exact Subring.mem_center_iff.mp r.1.2 _ }
  map_one := σ.apply_one
  map_mul := σ.apply_mul
  involutive := σ.apply_apply

@[simp] theorem overRationalFixedCenter_apply (a : B) :
    σ.overRationalFixedCenter a = σ a := rfl

variable [FiniteDimensional ℚ B]

scoped instance rationalCenterRatFinite : FiniteDimensional ℚ (RationalCenter B) :=
  inferInstanceAs (Module.Finite ℚ (Subalgebra.center ℚ B))

scoped instance rationalCenterNumberField : NumberField (RationalCenter B) :=
  NumberField.of_module_finite ℚ (RationalCenter B)

scoped instance rationalCenterFinite : FiniteDimensional (RationalCenter B) B :=
  Module.Finite.of_restrictScalars_finite ℚ (RationalCenter B) B

/-- The center is quadratic over its fixed subfield when the involution moves a central
element. -/
theorem isQuadraticExtension_rationalFixedCenter (hσ : σ.IsSecondKind) :
    Algebra.IsQuadraticExtension σ.rationalFixedCenter (RationalCenter B) := by
  obtain ⟨z, hz, hmove⟩ := hσ
  let g := asFirstKind σ.centerRestriction
  have hg : ∃ w : RationalCenter B, g w ≠ w :=
    ⟨⟨z, hz⟩, fun h => hmove (congrArg Subtype.val h)⟩
  exact ⟨unitaryEmbeddingFixedField_finrank g hg⟩

private def centerAutOverFixedCenter : RationalCenter B ≃ₐ[σ.rationalFixedCenter] RationalCenter B where
  toFun := σ.centerRestriction
  invFun := σ.centerRestriction
  left_inv := σ.centerRestriction.apply_apply
  right_inv := σ.centerRestriction.apply_apply
  map_mul' a b := by rw [σ.centerRestriction.apply_mul, mul_comm]
  map_add' := σ.centerRestriction.apply_add
  commutes' r := Subtype.ext ((σ.mem_rationalFixedCenter r.1).mp r.2)

/-- On the center the involution is the quadratic conjugation over the fixed field. -/
theorem apply_center_eq_conjugation (hσ : σ.IsSecondKind) (z : RationalCenter B) :
    letI := σ.isQuadraticExtension_rationalFixedCenter hσ
    σ (z : B) = (conjugation σ.rationalFixedCenter (RationalCenter B) z : B) := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  obtain ⟨a, ha, hmove⟩ := hσ
  have hne : σ.centerAutOverFixedCenter ≠ 1 := fun h =>
    hmove (congrArg (fun c : RationalCenter B ≃ₐ[σ.rationalFixedCenter] RationalCenter B =>
      (c ⟨a, ha⟩ : B)) h)
  exact congrArg (fun c : RationalCenter B ≃ₐ[σ.rationalFixedCenter] RationalCenter B =>
    (c z : B)) (conjugation_unique _ _ _ hne)

end Langlands.Shimura.AlgebraInvolution
