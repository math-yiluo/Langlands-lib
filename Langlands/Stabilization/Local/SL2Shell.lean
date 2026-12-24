import Langlands.Endoscopy.EllipticSL2.SplitOrbit
import Langlands.HarmonicAnalysis.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The first weighted shell of the split torus in SL₂ over ℚ₃ -/

noncomputable section
open scoped MatrixGroups
open MeasureTheory Metric TopologicalSpace Classical

namespace Langlands.Stabilization.Local.SL2Check
open HarmonicAnalysis Endoscopy.EllipticSL2

abbrev G := SL(2, ℚ_[3])

/-- The hyperspecial set, in integral coordinates. -/
def K : Set G := {g | ∀ i j, ‖g.val i j‖ ≤ 1}

def spherical : G → ℂ := K.indicator (fun _ => 1)

def t : ℚ_[3]ˣ := Units.mk0 2 (by norm_num)

def gamma : G := splitRep t

def gap : ℚ_[3] := (t : ℚ_[3]) - ↑t⁻¹

def upper (x : ℚ_[3]) : G :=
  ⟨!![1,x;0,1], by simp [Matrix.det_fin_two]⟩

/-- Upper triangular slice, parametrized by its off-diagonal entry. -/
def slice (y : ℚ_[3]) : G :=
  (upper (y / gap))⁻¹ * gamma * upper (y / gap)

/-- Length of the Iwasawa interval in lattice units. -/
def weight (x : ℚ_[3]) : ℝ := Real.log (max 1 ‖x‖) / Real.log 3

local instance intsMeasurable : MeasurableSpace ℤ_[3] := borel _
local instance intsBorel : BorelSpace ℤ_[3] := ⟨rfl⟩

/-- Additive Haar measure with mass one on the integral ball. -/
def dy : Measure ℤ_[3] := Measure.addHaarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- The regular weighted integral on the spherical unit in the upper chart,
after absorbing the square root of the discriminant into the coordinate. -/
def weighted : ℂ := ∫ y : ℤ_[3], spherical (slice y) * weight (y / gap) ∂dy

def ShellStatement : Prop :=
  gap ≠ 0 ∧ ‖gap‖ = 1 / 3 ∧ IsCompact K ∧ IsClopen K ∧
  (∃ f : SchwartzBruhat G, (f : G → ℂ) = spherical) ∧
  (∀ k ∈ K, ∀ g : G, spherical (k * g) = spherical g ∧ spherical (g * k) = spherical g) ∧
  (∀ x : ℚ_[3], ∃ b : G, b.val 0 1 = 0 ∧ ‖b.val 0 0‖ = max 1 ‖x‖ ∧
    ∃ k ∈ K, upper x = b * k) ∧
  (∀ y : ℚ_[3], slice y ∈ K ↔ ‖y‖ ≤ 1) ∧
  (∀ y : ℤ_[3], weight (y / gap) = if PadicInt.toZMod y = 0 then 0 else 1) ∧
  weighted = 2 / 3

end Langlands.Stabilization.Local.SL2Check
