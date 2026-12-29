import Langlands.Stabilization.Local.Weighted.Expansions.InducingSquare
import Langlands.Stabilization.Local.Weighted.Expansions.TorusSplitting
import Langlands.Stabilization.Local.Weighted.Expansions.HeightDual
import Langlands.Stabilization.Local.Weighted.Expansions.UnitaryLift

/-! # The two twist axes from a splitting of the height lattice -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Spectral MeasureTheory
open scoped Spectral

variable {H X Y : Type} [AddCommGroup H] [Module ℝ H] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] {Λ : AddSubgroup H} {M : AddSubgroup X} {N : AddSubgroup Y}
  {D : Type} [CommGroup D] [TopologicalSpace D] [MeasurableSpace D]
  [MeasurableSpace (PontryaginDual D)]

/-- Choices for the twist axes with fixed groups, height maps and measures. -/
structure HeightAxes (e : Λ ≃+ M × N) (h : D →* Multiplicative N) (K : OpenSubgroup D)
    (μ : Measure D) (dq : Measure (RealTorus M)) (du : Measure (RealTorus N))
    (dt : Measure (RealTorus Λ)) where
  compact : IsCompact (K : Set D)
  positive : 0 < μ.real (K : Set D)
  extend : (K →* ℂˣ) → D →* ℂˣ
  restrict : ∀ χ (c : K), extend χ c.val = χ c
  unitary : ∀ χ : K →* ℂˣ, Continuous χ → ∃ κ : PontryaginDual D,
    ∀ y, (κ y : ℂ) = (extend χ y : ℂ)
  join : RealTorus M × RealTorus N ≃ᵐ RealTorus Λ
  add : ∀ p q, join (p + q) = join p + join q
  product : ∀ x s t, phase x (join (s, t)) = phase (e x).1 s * phase (e x).2 t
  measure : MeasurePreserving join (dq.prod du) dt
  ν : Measure (PontryaginDual D)
  [haar : ν.IsHaarMeasure]
  dual : IsDualHaar μ ν
  w : RealTorus N → PontryaginDual D
  measurable : Measurable w
  value : ∀ u y, (w u y : ℂ) = phase (h y).toAdd u
  parametrizes :
    let L := (dualLevel K : Set (PontryaginDual D))
    Set.range w = L ∧ ν.restrict L = ν L • du.map w

namespace HeightAxes

variable {e : Λ ≃+ M × N} {h : D →* Multiplicative N} {K : OpenSubgroup D}
  {μ : Measure D} {dq : Measure (RealTorus M)} {du : Measure (RealTorus N)}
  {dt : Measure (RealTorus Λ)} (S : HeightAxes e h K μ dq du dt)
  [IsProbabilityMeasure dq] [IsProbabilityMeasure du] [IsProbabilityMeasure dt]
  [dt.IsAddHaarMeasure]

/-- The quotient lift and vertical inclusion are the two coordinate axes. -/
abbrev toAxes (d : D) : TwistAxes Λ where
  D := D
  C := K.toSubgroup
  d := d
  volume := μ.real (K : Set D)
  positive := S.positive
  extend := S.extend
  restrict := S.restrict
  Q := RealTorus M
  U := RealTorus N
  dq := dq
  du := du
  dt := dt
  lift s := S.join (s, 0)
  vertical t := S.join (0, t)
  join := S.join
  add s t := by simpa using S.add (s, 0) (0, t)
  measure := S.measure
  fibrePhase u := (S.w u d : ℂ)⁻¹

variable [IsTopologicalGroup D] [T2Space D] [LocallyCompactSpace D]
  [TotallyDisconnectedSpace D] [SecondCountableTopology D] [BorelSpace D]
  [BorelSpace (PontryaginDual D)] [μ.IsHaarMeasure]

/-- Give the dual coordinates for these axes using the same primal measure. -/
def toDual (d : D) : (S.toAxes d).DualCoordinates where
  tg := inferInstanceAs (IsTopologicalGroup D)
  haus := inferInstanceAs (T2Space D)
  lc := inferInstanceAs (LocallyCompactSpace D)
  td := inferInstanceAs (TotallyDisconnectedSpace D)
  sc := inferInstanceAs (SecondCountableTopology D)
  meas := inferInstanceAs (MeasurableSpace D)
  borel := inferInstanceAs (BorelSpace D)
  dualMeas := inferInstanceAs (MeasurableSpace (PontryaginDual D))
  dualBorel := inferInstanceAs (BorelSpace (PontryaginDual D))
  μ := μ
  ν := S.ν
  haar := inferInstanceAs μ.IsHaarMeasure
  dualHaar := S.haar
  dual := S.dual
  volume := rfl
  opened := K.isOpen
  compact := S.compact
  w := S.w
  measurable := S.measurable
  parametrizes := S.parametrizes
  phase _ := rfl

end HeightAxes

/-- Construct the axes and identify both phases for every twisting fibre. -/
def HeightAxesStatement : Prop :=
  ∀ {H X Y : Type} [AddCommGroup H] [Module ℝ H] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {Λ : AddSubgroup H} {M : AddSubgroup X} {N : AddSubgroup Y}
    {D : Type} [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [LocallyCompactSpace D] [TotallyDisconnectedSpace D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)],
    FullLattice Λ → FullLattice M → FullLattice N →
    ∀ (e : Λ ≃+ M × N) (h : D →* Multiplicative N) (K : OpenSubgroup D),
    IsCompact (K : Set D) → Function.Surjective h → h.ker = K.toSubgroup →
    ∀ (μ : Measure D) [μ.IsHaarMeasure]
      (dq : Measure (RealTorus M)) [dq.IsAddHaarMeasure] [IsProbabilityMeasure dq]
      (du : Measure (RealTorus N)) [du.IsAddHaarMeasure] [IsProbabilityMeasure du]
      (dt : Measure (RealTorus Λ)) [dt.IsAddHaarMeasure] [IsProbabilityMeasure dt],
    ∃ S : HeightAxes e h K μ dq du dt, ∀ (d : D) (x : Λ), (e x).2 = (h d).toAdd →
      (∀ s : RealTorus M, phase (-x) ((S.toAxes d).lift s) = phase (-(e x).1) s) ∧
      ∀ u : RealTorus N, ((S.toDual d).w u d : ℂ)⁻¹ = phase (-x) ((S.toAxes d).vertical u)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.HeightAxes.toAxes
#check Langlands.Stabilization.Local.Weighted.Expansions.HeightAxes.toDual
#check Langlands.Stabilization.Local.Weighted.Expansions.HeightAxesStatement
