import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

/-! # Division by affine factors in vertical strips -/

noncomputable section
namespace Langlands.Stabilization.Local.Archimedean

universe v e

/-- An affine equation for a polar hyperplane, with nonzero linear part. -/
structure TubeFactor (V : Type v) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  linear : V →L[ℂ] ℂ
  ne : linear ≠ 0
  shift : ℂ

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : Type e} [NormedAddCommGroup E]

def TubeFactor.value (a : TubeFactor V) (z : V) : ℂ := a.linear z + a.shift

def tubeProduct (L : List (TubeFactor V)) (z : V) : ℂ := (L.map fun a => a.value z).prod

/-- Rapid decay on every closed tube with compact real projection in `U`. -/
def RapidOnTubes (re : V → E) (U : Set E) (F : V → ℂ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ U → ∀ N : ℕ, ∃ C : ℝ,
    ∀ z, re z ∈ K → (1 + ‖z‖) ^ N * ‖F z‖ ≤ C

/-- A holomorphic function has rapid decay in vertical strips if it does after
multiplication by a finite product of affine factors with repetitions allowed. -/
def VerticalDivisionStatement : Prop :=
  ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {E : Type e} [NormedAddCommGroup E] [LocallyCompactSpace E]
    (re : V →+ E), Continuous re → ∀ U : Set E, IsOpen U →
    ∀ F : V → ℂ, (∀ z, re z ∈ U → AnalyticAt ℂ F z) → ∀ L : List (TubeFactor V),
      RapidOnTubes re U (fun z => tubeProduct L z * F z) → RapidOnTubes re U F

end Langlands.Stabilization.Local.Archimedean
