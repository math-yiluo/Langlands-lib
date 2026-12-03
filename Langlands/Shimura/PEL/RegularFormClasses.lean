import Langlands.Shimura.PEL.RegularSkewForms
import Langlands.Global.Adelic
import Mathlib.GroupTheory.GroupAction.Defs

/-! # Locally standard regular PEL forms and their positive rational classes -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.Shimura.PEL

open Global

universe u

variable {A : Type u} [Ring A] [Algebra ℚ A]
  (σ : AlgebraInvolution ℚ A)

local notation "Af" => FiniteAdeles ℚ

/-- A symmetric twist with a real isometry and a full finite-adelic similitude
to the reference form. -/
structure LocallyStandardRegularForm where
  unit : Aˣ
  symmetric : σ (unit : A) = (unit : A)
  real_factor : ∃ g : (ℝ ⊗[ℚ] A)ˣ,
    (1 : ℝ) ⊗ₜ[ℚ] (unit : A) = (g : ℝ ⊗[ℚ] A) * (σ.baseChange ℝ) g
  finite_factor : ∃ (c : Afˣ) (g : (Af ⊗[ℚ] A)ˣ),
    (1 : Af) ⊗ₜ[ℚ] (unit : A) =
      algebraMap Af (Af ⊗[ℚ] A) (c : Af) * (g : Af ⊗[ℚ] A) * (σ.baseChange Af) g

namespace LocallyStandardRegularForm

/-- The untwisted form gives the distinguished representative. -/
def standard : LocallyStandardRegularForm σ where
  unit := 1
  symmetric := by simp
  real_factor := ⟨1, by simp [← Algebra.TensorProduct.one_def]⟩
  finite_factor := ⟨1, 1, by simp [← Algebra.TensorProduct.one_def]⟩

/-- Rational units that preserve positivity when used as form multipliers. -/
def positiveRationalUnits : Subgroup ℚˣ where
  carrier := {c | 0 < (c : ℚ)}
  one_mem' := by
    change (0 : ℚ) < 1
    exact zero_lt_one
  mul_mem' := by
    intro x y hx hy
    change 0 < (x : ℚ) at hx
    change 0 < (y : ℚ) at hy
    change 0 < (x : ℚ) * (y : ℚ)
    exact mul_pos hx hy
  inv_mem' := by
    intro x hx
    change 0 < (x : ℚ) at hx
    change 0 < ((x⁻¹ : ℚˣ) : ℚ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hx

@[simp] theorem mem_positiveRationalUnits (c : ℚˣ) :
    c ∈ positiveRationalUnits ↔ 0 < (c : ℚ) := Iff.rfl

/-- Congruence by units of the regular module with a positive rational scalar. -/
@[instance_reducible]
def congruenceAction : MulAction (Aˣ × positiveRationalUnits) Aˣ where
  smul g s := g.1 * s * σ.units g.1 *
    AlgebraInvolution.scalarUnits ((g.2 : ℚˣ)⁻¹)
  one_smul s := by
    change (1 : Aˣ) * s * σ.units 1 * AlgebraInvolution.scalarUnits ((1 : ℚˣ)⁻¹) = s
    simp
  mul_smul g h s := by
    let c : ℚˣ →* Aˣ := AlgebraInvolution.scalarUnits
    let a : ℚˣ := g.2
    let b : ℚˣ := h.2
    change (g.1 * h.1) * s * σ.units (g.1 * h.1) * c ((a * b)⁻¹) =
      g.1 * (h.1 * s * σ.units h.1 * c b⁻¹) * σ.units g.1 * c a⁻¹
    have hc : c b⁻¹ * σ.units g.1 = σ.units g.1 * c b⁻¹ :=
      (AlgebraInvolution.scalarUnits_commute b⁻¹ (σ.units g.1)).eq
    calc
      _ = g.1 * (h.1 * s * σ.units h.1 * (σ.units g.1 * c b⁻¹)) * c a⁻¹ := by
        rw [σ.units_mul, mul_inv_rev, map_mul]
        simp only [mul_assoc]
      _ = _ := by rw [← hc]; simp only [mul_assoc]

/-- The congruence relation induced by positive rational similitudes on the regular module. -/
def classSetoid : Setoid (LocallyStandardRegularForm σ) := by
  letI := congruenceAction σ
  exact (MulAction.orbitRel (Aˣ × positiveRationalUnits) Aˣ).comap
    LocallyStandardRegularForm.unit

/-- Rational similitude classes of the actual locally standard twists. -/
abbrev Classes := Quotient (classSetoid σ)

/-- The class of a specified form unit. -/
def classOf (s : LocallyStandardRegularForm σ) : Classes σ := Quotient.mk _ s

instance : Nonempty (Classes σ) := ⟨classOf σ (standard σ)⟩

theorem classOf_eq_iff (s t : LocallyStandardRegularForm σ) :
    classOf σ s = classOf σ t ↔
      ∃ (g : Aˣ) (c : ℚˣ), 0 < (c : ℚ) ∧
        (g : A) * (s.unit : A) * σ (g : A) = (t.unit : A) * algebraMap ℚ A (c : ℚ) := by
  let := congruenceAction σ
  change Quotient.mk (classSetoid σ) s = Quotient.mk (classSetoid σ) t ↔ _
  rw [eq_comm, Quotient.eq]
  change MulAction.orbitRel (Aˣ × positiveRationalUnits) Aˣ t.unit s.unit ↔ _
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  change (∃ h : Aˣ × positiveRationalUnits,
    h.1 * s.unit * σ.units h.1 * AlgebraInvolution.scalarUnits ((h.2 : ℚˣ)⁻¹) = t.unit) ↔ _
  simp only [map_inv, mul_inv_eq_iff_eq_mul]
  constructor
  · rintro ⟨⟨g, c⟩, h⟩
    exact ⟨g, c.val, (mem_positiveRationalUnits _).mp c.property, congrArg Units.val h⟩
  · rintro ⟨g, c, hc, h⟩
    exact ⟨(g, ⟨c, (mem_positiveRationalUnits c).mpr hc⟩), Units.ext h⟩

/-- Equality of classes is exactly positive rational similitude of the
associated twists of a reference skew form on the left regular module. -/
theorem classOf_eq_iff_form_similitude (s t : LocallyStandardRegularForm σ)
    (ψ : LinearMap.BilinForm ℚ A) (hψ : ψ.Nondegenerate)
    (hright : ∀ b x y : A, ψ (x * b) y = ψ x (y * σ b)) :
    classOf σ s = classOf σ t ↔
      ∃ (g : Aˣ) (c : ℚˣ), 0 < (c : ℚ) ∧
        ∀ x y : A, regularFormTwist ψ s.unit (x * (g : A)) (y * (g : A)) =
          (c : ℚ) * regularFormTwist ψ t.unit x y := by
  simp only [classOf_eq_iff, regularFormTwist_similitude_iff σ ψ hright hψ]

end LocallyStandardRegularForm
end Langlands.Shimura.PEL
