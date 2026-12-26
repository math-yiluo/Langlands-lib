import Langlands.Stabilization.Local.Archimedean.ChamberTransform
import Langlands.Stabilization.Local.Archimedean.RationalWeightedCharacter

/-! # The compact rational character for one inducing family (MW IX.5.8) -/

noncomputable section
open Langlands.GMFamily Langlands.TraceFormula.Ordinary.OutsideSplitting
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Langlands.Stabilization.Local.Archimedean

open WeightedReal
universe u v

/-- Data for one elliptic inducing character. The chambers are those of the inducing Levi
with space `a`. Arthur's operator is computed on the intermediate Levi with space `m`.
The real and imaginary coordinates of the inducing twist enter both the intertwining
family and the integrated representation. -/
structure RealInducer (C : Type v) [AddCommGroup C] [Module ℂ C] where
  E : Type u
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  [meas : MeasurableSpace E]
  [borel : BorelSpace E]
  roots : Finset E
  a : Submodule ℝ E
  m : Submodule ℝ E
  le : m ≤ a
  V : Type u
  [add : AddCommGroup V]
  [modV : Module ℂ V]
  A : Type u
  [ring : Ring A]
  [alg : Algebra ℂ A]
  family : IntertwiningFamily m V A
  tr : A →ₗ[ℂ] ℂ
  parameter : a → a → V
  T : a → a → C →ₗ[ℂ] A
  w : parabolics roots a → a → ℝ
  partition : Chamber.IsPartition w
  smooth : ∀ P, ContDiff ℝ ∞ (w P)
  bound : C → parabolics roots a → ℝ
  shift : parabolics roots a → ℝ → a
  deep : ∀ P b, Deep P b (shift P b)

attribute [instance] RealInducer.norm RealInducer.inner RealInducer.fd RealInducer.meas
  RealInducer.borel RealInducer.add RealInducer.modV RealInducer.ring RealInducer.alg

namespace RealInducer

variable {C : Type v} [AddCommGroup C] [Module ℂ C] (D : RealInducer.{u,v} C)

/-- Rational weighted character at the inducing twist `ν + 2πi t`. -/
def J (f : C) (ν t : D.a) : ℂ := D.family.rationalWeightedCharacter D.roots D.tr
  (D.T ν t f) (D.parameter ν t)

/-- Arthur's sum before passage to the limit in the auxiliary parameter. -/
def auxiliary (f : C) (ν t : D.a) (x : D.m) : ℂ :=
  cM D.roots D.m (D.family.ratTraceFamily D.tr (D.T ν t f) (D.parameter ν t)) (innerSL ℝ x)

/-- Only the shifts deep enough for the particular test enter the hypotheses. -/
structure Regular : Prop where
  estimates : ∀ f P, ChamberEstimates (D.J f) P (D.bound f P)
  limits : ∀ f P ν, Deep P (D.bound f P) ν → ∀ᵐ t,
    Tendsto (D.auxiliary f ν t) (approach D.roots D.m) (𝓝 (D.J f ν t))

/-- The initial choice of shift for each test and chamber. -/
def contour (f : C) (P : parabolics D.roots D.a) : D.a := D.shift P (D.bound f P)

/-- Height function at zero imaginary twist. -/
def heights (f : C) := chamberTransform D.w (D.contour f) (D.J f)

/-- The double integral for the compact rational character at twist `2πi u`. -/
def compactJ (f : C) (u : D.a) : ℂ :=
  compactTransform D.w (D.contour f) (fun ν t => D.J f ν (t + u))

/-- Weyl comparison of two inducing presentations, with a scalar change in the
distribution. Only the original rational characters on compatible deep slices are compared. -/
def Relabels (D' : RealInducer.{u,v} C) (u : D.a) (u' : D'.a) (c : ℂ) : Prop :=
  ∃ (e : D.a ≃ₗᵢ[ℝ] D'.a) (q : parabolics D.roots D.a ≃ parabolics D'.roots D'.a),
    (∀ P X, D.w P X = D'.w (q P) (e X)) ∧
    ∀ f P, ∃ ν, Deep P (D.bound f P) ν ∧ Deep (q P) (D'.bound f (q P)) (e ν) ∧
      ∀ᵐ t, D.J f ν (t + u) = c * D'.J f (e ν) (e t + u')

end RealInducer

/-- Linearity for variable polar bounds, the Fourier description of the unitary twists,
vanishing and comparison under changes of inducing data in IX.5.8. -/
def CompactRationalCharacterStatement : Prop :=
  ∀ {C : Type v} [AddCommGroup C] [Module ℂ C] (D : RealInducer.{u,v} C), D.Regular →
    (∃ T : C →ₗ[ℂ] (D.a → ℂ), ∀ f, T f = D.compactJ f) ∧
    (∀ f, ContDiff ℝ ∞ (D.heights f) ∧ HasCompactSupport (D.heights f) ∧
      D.compactJ f = heightHat (D.heights f)) ∧
    (∀ f, (∀ P, ∀ᵐ t, D.J f (D.contour f P) t = 0) → D.compactJ f = 0) ∧
    ∀ (D' : RealInducer.{u,v} C), D'.Regular → ∀ u u' c, D.Relabels D' u u' c →
      ∀ f, D.compactJ f u = c * D'.compactJ f u'

end Langlands.Stabilization.Local.Archimedean
