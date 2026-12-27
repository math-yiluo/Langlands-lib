import Langlands.Endoscopy.Nonstandard.UnitRealizationSteps

/-! # Positive masses of matched centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory Filter
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie
  Weighted.RationalLie _root_.Topology

attribute [local instance] pointTopology pointMeasurable Nonstandard.lieTopology
attribute [local instance high] Nonstandard.quotientMeasurable

/-- For matched measure families at corresponding regular points of a
nonstandard triple with `p`-unit root scales, all positive parts of the
stabilizers have the same mass. -/
def MatchedMassStatement : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] {A B : DiagramPinned F K} (T : Triple A B),
    Module.finrank ℤ A.datum.X ≤ n → Module.finrank ℤ B.datum.X ≤ n →
    N < ringChar (LocalField.ResidueField F) →
    (∀ i, 0 < T.b i ∧ RatPrimeUnit (ringChar (LocalField.ResidueField F)) (T.b i)) →
    ∀ (dg : AmbientHaar A) (dh : AmbientHaar B) (X : ToralPoint A.datum K), ToralRegular X →
    ∀ (D : StableFamily dg X) (E : StableFamily dh (T.toLeviTriple.lieMap X)),
      T.toLeviTriple.MatchedMeasures D E → ∀ i k,
        (E.measures k).dt (positiveStabilizer B (E.point k)) =
          (D.measures i).dt (positiveStabilizer A (D.point i))

/-- The positive masses give the matched positive normalization. -/
def MatchedPositiveReductionStatement : Prop :=
  MatchedMassStatement → MatchedPositiveStatement

/-- The rational stabilizers of matched regular points of a nonstandard triple
with `p`-unit root scales are related by continuous homomorphisms in both
directions whose two composites are the same power prime to `p`. Near zero,
the first one carries Lie exponentials to Lie exponentials of a multiple,
prime to `p`, of the centralizer identification. -/
def CentralizerIsogenyStatement : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] {A B : DiagramPinned F K} (T : Triple A B),
    Module.finrank ℤ A.datum.X ≤ n → Module.finrank ℤ B.datum.X ≤ n →
    N < ringChar (LocalField.ResidueField F) →
    (∀ i, 0 < T.b i ∧ RatPrimeUnit (ringChar (LocalField.ResidueField F)) (T.b i)) →
    ∀ (X : ToralPoint A.datum K), ToralRegular X →
    ∀ (Y : A.lie) (Z : B.lie), Y ∈ stableToralClass A.pin X →
      Z ∈ stableToralClass B.pin (T.toLeviTriple.lieMap X) →
    ∀ e : centralizerLie A Y ≃ₗ[F] centralizerLie B Z,
      T.toLeviTriple.IdentifiesCentralizers X Y Z e →
    ∃ (m k : ℕ)
      (f : MulAction.stabilizer (rationalPoints A.group) Y →*
        MulAction.stabilizer (rationalPoints B.group) Z)
      (g : MulAction.stabilizer (rationalPoints B.group) Z →*
        MulAction.stabilizer (rationalPoints A.group) Y),
      ¬ ringChar (LocalField.ResidueField F) ∣ m ∧ ¬ ringChar (LocalField.ResidueField F) ∣ k ∧
      Continuous f ∧ Continuous g ∧ (∀ t, g (f t) = t ^ m) ∧ (∀ s, f (g s) = s ^ m) ∧
      ∃ O : Set (centralizerLie A Y), IsOpen O ∧ 0 ∈ O ∧
        ∀ V ∈ O, ∀ t : MulAction.stabilizer (rationalPoints A.group) Y,
          IsLieExponential A.group V.val t.val →
          IsLieExponential B.group (k • (e V).val) (f t).val

/-- The stabilizer comparison gives the equality of positive masses. -/
def MatchedMassReductionStatement : Prop :=
  CentralizerIsogenyStatement → MatchedMassStatement

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization
