import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeDiscreteSeries

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Langlands.RealReductive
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
local notation "R" => harrisSimilitude D C

/-- The norm-one equivalence identifies unitarity and the square-integrability condition. -/
theorem isDiscreteSeries_map_normOneZeroGroupEquiv_iff :
    HarrisSimilitudeDiscreteSeriesStatement.{u,v,w,h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro P μ ψ hψ
  let e := (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)).toHomeomorph.toMeasurableEquiv
  have hunit : IsUnitaryOnZeroGroup R (harrisHilbertRepresentation D C P) ↔
      P.IsUnitaryOnNormOne :=
    ⟨fun h g => h (e g), fun h g => h (e.symm g)⟩
  have hfinite (x : P.Space) :
      x ∈ kFiniteVectors P.linearAction (RealReductiveGroup.maximalCompact R) ↔
        x ∈ P.finitePart.toSubmodule := by
    rw [kFiniteVectors, finitePart_harrisSimilitude_eq D C P.linearAction hψ]
  have hcoeff (x y : P.Space) :
      MemLp (fun g : RealReductiveGroup.zeroGroup R => ⟪x, P.action g y⟫_ℂ)
        2 (Measure.map e μ) ↔
      MemLp (fun g : normOne σ => ⟪x, P.action g y⟫_ℂ) 2 μ :=
    e.memLp_map_measure_iff
  refine and_congr hunit ?_
  constructor
  · intro h x y
    exact (hcoeff x y).mp
      (h (x : P.Space) ((hfinite x).mpr x.property) (y : P.Space) ((hfinite y).mpr y.property))
  · intro h x hx y hy
    exact (hcoeff x y).mpr (h ⟨x, (hfinite x).mp hx⟩ ⟨y, (hfinite y).mp hy⟩)

end Langlands.RealReductive.Bridge
