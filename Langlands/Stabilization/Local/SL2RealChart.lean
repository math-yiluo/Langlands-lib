import Langlands.Endoscopy.EllipticSL2.SplitOrbit
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Matrix.Normed

/-! # Spherical tests and a split regular orbit in real SL₂ -/

noncomputable section
open MeasureTheory
open scoped MatrixGroups ContDiff SchwartzMap Matrix.Norms.Elementwise
namespace Langlands.Stabilization.Local.SL2Real

abbrev G := SL(2, ℝ)
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- The squared Frobenius norm. -/
def energy (g : Mat) := g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2

def Radial (f : ℝ → ℝ) : Prop := ContDiff ℝ ∞ f ∧ ∀ z, 9 ≤ z → f z = 0

def test (f : ℝ → ℝ) (g : G) : ℝ := f (energy g.val)

abbrev K := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

def turn (p : K) : G :=
  ⟨!![p.val.1,p.val.2;-p.val.2,p.val.1], by
    simpa [Matrix.det_fin_two, sq] using p.property⟩

def upper (x : ℝ) : G := ⟨!![1,x;0,1], by simp [Matrix.det_fin_two]⟩

def t : ℝˣ := Units.mk0 2 (by norm_num)
def gamma : G := Endoscopy.EllipticSL2.splitRep t
def gap : ℝ := (t : ℝ) - ↑t⁻¹

def slice (y : ℝ) := (upper (y / gap))⁻¹ * gamma * upper (y / gap)

/-- Length from the upper height zero to the opposite Iwasawa height. -/
def weight (x : ℝ) := Real.log (Real.sqrt (1 + x ^ 2))

def raw (f : ℝ → ℝ) := ∫ y : ℝ, test f (slice y) * weight (y / gap)

/-- The even Abel transform in logarithmic height coordinates. -/
def height (f : ℝ → ℝ) (H : ℝ) : ℝ :=
  ∫ y : ℝ, f ((Real.exp H)^2 + (Real.exp (-H))^2 + y^2)

def ChartStatement : Prop :=
  gap = 3 / 2 ∧ (∀ y : ℝ, (slice y).val = !![2,y;0,1/2]) ∧
  (∀ x : ℝ, ∃ (b : G) (p : K), b.val 0 1 = 0 ∧ 0 < b.val 0 0 ∧
    upper x = b * turn p ∧ weight x = Real.log (b.val 0 0)) ∧
  ∀ f, Radial f →
    ContDiff ℝ ∞ (fun A : Mat => f (energy A)) ∧ HasCompactSupport (test f) ∧
    (∀ p q : K, ∀ g, test f (turn p * g * turn q) = test f g) ∧
    (∀ H, Integrable (fun y : ℝ => f ((Real.exp H)^2 + (Real.exp (-H))^2 + y^2))) ∧
    (∃ h : 𝓢(ℝ, ℂ), HasCompactSupport h ∧ ∀ H, h H = ↑(height f H)) ∧
    (∀ H, height f (-H) = height f H) ∧
    Integrable (fun y : ℝ => test f (slice y) * weight (y / gap)) ∧
    raw f = ∫ y : ℝ, f (17 / 4 + y^2) * (Real.log (1 + (2*y/3)^2) / 2)

end Langlands.Stabilization.Local.SL2Real
