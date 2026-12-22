import Langlands.Endoscopy.Nonstandard.TripleTransfer
import Langlands.Endoscopy.Weighted.HyperspecialExponential
import Langlands.Endoscopy.Weighted.GoodPrime

/-! # The nonstandard Lie algebra unit identity in characteristic zero -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory
open scoped _root_.CategoryTheory.MonObj ValuativeRel

variable {F K : Type} [Field F] [Field K] [Algebra F K]

attribute [local instance] pointTopology pointMeasurable

/-- A rational number of `p`-adic valuation zero. -/
def RatPrimeUnit (p : ℕ) (x : ℚ) : Prop :=
  ¬ p ∣ x.num.natAbs ∧ ¬ p ∣ x.den

/-- Waldspurger §4.10: in characteristic zero and for residue characteristic
larger than a bound depending only on the rank, the indicator of the first
hyperspecial Lie lattice transfers to that of the second along a nonstandard
triple with positive `p`-unit scales. The ambient Haar measures give the
hyperspecial subgroups mass one and the centralizer measures correspond as in
§3.10. -/
def NonstandardUnitStatement : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] {A B : DiagramPinned F K} (T : Triple A B),
    Module.finrank ℤ A.datum.X ≤ n → Module.finrank ℤ B.datum.X ≤ n →
    N < ringChar (LocalField.ResidueField F) →
    (∀ i, 0 < T.b i ∧ RatPrimeUnit (ringChar (LocalField.ResidueField F)) (T.b i)) →
    ∀ (M₁ : IntegralModel ↥𝒪[F] F A.group) (M₂ : IntegralModel ↥𝒪[F] F B.group),
      IsReductive M₁.group → IsReductive M₂.group →
      ∀ (dg : AmbientHaar A) (dh : AmbientHaar B),
        dg.val (M₁.integralPoints : Set (rationalPoints A.group)) = 1 →
        dh.val (M₂.integralPoints : Set (rationalPoints B.group)) = 1 →
        ∀ (f : LieTest A) (h : LieTest B),
          f.val = (hyperspecialLattice M₁).indicator 1 →
          h.val = (hyperspecialLattice M₂).indicator 1 →
          T.toLeviTriple.Matches dg dh f h

end Langlands.Endoscopy.Nonstandard
