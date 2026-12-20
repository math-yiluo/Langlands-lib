import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Coordinates of a complete discrete valuation ring with perfect residue field -/

namespace Langlands.CommutativeAlgebra

open IsLocalRing

universe u v

/-- A parameter in equal positive characteristic determines the coordinates
uniquely. A map from a perfect coefficient disc with the same parameter is
the coefficientwise map specified by reduction on constants. -/
def PerfectDiscStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [CharP R p] [PerfectRing (ResidueField R) p] (π : R), Irreducible π →
    ∃! e : PowerSeries (ResidueField R) ≃+* R,
      e PowerSeries.X = π ∧ (∀ a, residue R (e (PowerSeries.C a)) = a) ∧
      ∀ (k : Type v) [Field k] [PerfectRing k p] (ι : k →+* ResidueField R)
        (f : PowerSeries k →+* R), f PowerSeries.X = π →
        (∀ a, residue R (f (PowerSeries.C a)) = ι a) →
        ∀ x, f x = e (PowerSeries.map ι x)

end Langlands.CommutativeAlgebra
