import Langlands.Endoscopy.SU21.Coordinates
import Langlands.Endoscopy.TateRecovery
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.LocallyConstant.Basic

/-! # Normalized induction and Jacquet integrals for the nonsplit rank-one group

AGIKMS §2.7, pp. 59–61. The characters on the two diagonal entries are
kept separate. The integral expressions here precede continuation.
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root

namespace Langlands.Endoscopy.SU21

universe u v
variable (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

local notation "ι" => fieldInvolution F E

/-- The norm-one torus on field points. -/
def normOne : Subgroup Eˣ := (MonoidHom.id Eˣ * barUnit ι).ker

@[simp] theorem mem_normOne (a : Eˣ) : a ∈ normOne F E ↔ a * barUnit ι a = 1 := Iff.rfl

variable {E}

/-- The map `a ↦ a / ā` used for base change of the second character. -/
def ratio : Eˣ →* normOne F E where
  toFun a := ⟨a / barUnit ι a, by
    rw [mem_normOne, map_div, barUnit_barUnit, ← inv_div (barUnit ι a) a, inv_mul_cancel]⟩
  map_one' := by ext; simp
  map_mul' a b := by apply Subtype.ext; change a * b / barUnit ι (a * b) = _ * _
                     rw [map_mul]; exact mul_div_mul_comm _ _ _ _

variable [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E]

/-- The nontrivial Galois automorphism on units. -/
def barHom : ContinuousMonoidHom Eˣ Eˣ :=
  ⟨barUnit ι, (IsModuleTopology.continuous_of_linearMap
    (conjugation F E).toLinearMap).units_map (conjugation F E).toMonoidHom⟩

variable {F}

/-- The base change `μ̃` of a continuous character of the norm-one subgroup. -/
def baseChange (μ : ContinuousMonoidHom (normOne F E) ℂˣ) : Quasicharacter E :=
  μ.comp ⟨ratio F, (continuous_id.div' (barHom (E := E) F).continuous).subtype_mk _⟩

/-- The inducing character on `Eˣ` obtained from the two diagonal entries. -/
def inducingChar (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ) :
    Quasicharacter E := χ * (baseChange μ)⁻¹

variable (F)

/-- The first character on the target side of the standard intertwiner. -/
def reflected (χ : Quasicharacter E) : Quasicharacter E := (χ⁻¹).comp (barHom F)

variable {F}

section Induction

variable [CharZero E] [ValuativeRel E] [IsNonarchimedeanLocalField E]

/-- Locally constant functions on the actual special unitary group with the normalized
left transformation law. The inverse ratio is the middle entry of `m(a)`. -/
def induced (s : ℂ) (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ) :
    Submodule ℂ (group F E → ℂ) where
  carrier := { f | IsLocallyConstant f ∧ ∀ (a : Eˣ) (b : E) (c : TraceZero F E) (g : group F E),
    f (m F E a * n b c * g) =
      (χ a : ℂ) * (μ ((ratio F a)⁻¹) : ℂ) * TateRecovery.absPower a (s + 1) * f g }
  zero_mem' := ⟨IsLocallyConstant.zero, by simp⟩
  add_mem' := by
    rintro f h ⟨hf, hf'⟩ ⟨hh, hh'⟩
    exact ⟨hf.add hh, by intros; simp only [Pi.add_apply, hf', hh', mul_add]⟩
  smul_mem' := by
    rintro z f ⟨hf, hf'⟩
    exact ⟨hf.comp (fun a => z • a), by
      intros; simp only [Pi.smul_apply, smul_eq_mul, hf', mul_left_comm z]⟩

end Induction

section Integrals

variable [CharZero E] [MeasurableSpace E]

/-- Restriction to a right translate of the open cell in unipotent coordinates. -/
def cell (f : group F E → ℂ) (g : group F E) (b : E) (c : TraceZero F E) : ℂ :=
  f ((w F E)⁻¹ * n b c * g)

/-- The standard intertwining integral, with the central variable integrated first. -/
def intertwine (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))
    (f : group F E → ℂ) (g : group F E) : ℂ :=
  ∫ b, ∫ c, cell f g b c ∂dy.measure ∂dx.measure

/-- The Whittaker integral for the trace character on `E`. -/
def whittaker (ψE : UnitaryAdditiveCharacter E)
    (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))
    (f : group F E → ℂ) : ℂ :=
  ∫ b, ∫ c, cell f 1 b c * ψE.complex (-b) ∂dy.measure ∂dx.measure

end Integrals

end Langlands.Endoscopy.SU21
