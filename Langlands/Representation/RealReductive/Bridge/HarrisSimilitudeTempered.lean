import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeCompact
import Langlands.Representation.RealReductive.Bridge.SimilitudeSlices
import Langlands.Representation.RealReductive.Tempered

/-!
# Temperedness on the Harris norm-one slice

The linear real reductive and Harris definitions of temperedness agree
under pushforward of the norm-one measure for representations on which
the positive central scalars act through a character.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Langlands.RealReductive
open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "R" => harrisSimilitude D C

/-- The Hilbert space and jointly continuous full-group action of a Harris representation. -/
def harrisHilbertRepresentation (P : RealRepresentation.{u,v,w,h} D C) :
    HilbertRepresentation.{w,h} G where
  Space := P.Space
  action := P.action
  continuous_action := P.continuous_action

/-- The equivalent norm-one slices give the same unitarity and matrix coefficient conditions. -/
theorem isTempered_map_normOneZeroGroupEquiv_iff
    (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure G₁)
    {ψ : positiveRealScalars →* ℂˣ}
    (hψ : ∀ (r : positiveRealScalars) (x : P.Space),
      P.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x) :
    letI : Module.Finite ℚ A := D.finite_rat
    IsTempered R (harrisHilbertRepresentation D C P)
      (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ) ↔
      P.IsTempered μ := by
  let : Module.Finite ℚ A := D.finite_rat
  let e := (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)).toHomeomorph.toMeasurableEquiv
  have hunit : IsUnitaryOnZeroGroup R (harrisHilbertRepresentation D C P) ↔
      P.IsUnitaryOnNormOne :=
    ⟨fun h g => h (e g), fun h g => h (e.symm g)⟩
  have hfinite (x : P.Space) :
      x ∈ kFiniteVectors P.linearAction (RealReductiveGroup.maximalCompact R) ↔
        x ∈ P.finitePart.toSubmodule := by
    rw [kFiniteVectors, finitePart_harrisSimilitude_eq D C P.linearAction hψ]
  have hcoeff (x y : P.Space) (p : ℝ≥0∞) :
      MemLp (fun g : RealReductiveGroup.zeroGroup R => ⟪x, P.action g y⟫_ℂ)
        p (Measure.map e μ) ↔
      MemLp (fun g : G₁ => ⟪x, P.action g y⟫_ℂ) p μ :=
    e.memLp_map_measure_iff
  refine and_congr hunit (forall_congr' fun p => forall_congr' fun _ => ?_)
  constructor
  · intro h x y
    exact (hcoeff x y _).mp
      (h (x : P.Space) ((hfinite x).mpr x.property) (y : P.Space) ((hfinite y).mpr y.property))
  · intro h x hx y hy
    exact (hcoeff x y _).mpr (h ⟨x, (hfinite x).mp hx⟩ ⟨y, (hfinite y).mp hy⟩)

end Langlands.RealReductive.Bridge
