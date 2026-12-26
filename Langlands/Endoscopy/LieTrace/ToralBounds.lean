import Langlands.Endoscopy.LieTrace.ComparisonReduction

/-! # Integral toral parameters and the bounded supports of nonstandard rows -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel Nonstandard
open scoped ValuativeRel _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie
  Weighted.RationalLie LieKernel.Instances

section
variable {F K : Type} [Field F] [ValuativeRel F] [Field K] [Algebra F K]

/-- After scaling by `c`, every character value of the toral parameter is integral
over the valuation ring of `F`. -/
def ToralIntegral (A : DiagramPinned F K) (c : F) (X : ToralPoint A.datum K) : Prop :=
  ∀ χ, IsIntegral 𝒪[F] (algebraMap F K c * X χ)
end

/-- For each scaling `c`, a clopen set stable under rational conjugation that contains
an element of a regular toral class exactly when the scaled parameter is integral.
Every element of the Lie algebra lies in the set of some nonzero integral scaling. -/
def ToralCutoffStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    (A : DiagramPinned F K), IsConnectedReductive A.group →
    ∃ U : F → Set A.lie, (∀ c, IsClopen (U c)) ∧
      (∀ c (g : rationalPoints A.group) y, g • y ∈ U c ↔ y ∈ U c) ∧
      (∀ c X, ToralRegular X → ∀ y ∈ stableToralClass A.pin X,
        y ∈ U c ↔ ToralIntegral A c X) ∧
      ∀ y, ∃ c ∈ 𝒪[F], c ≠ 0 ∧ y ∈ U c

/-- The rational elements of regular toral classes whose parameter is integral after a
fixed nonzero scaling meet a single compact set up to rational conjugacy. -/
def ToralCompactnessStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    (A : DiagramPinned F K), IsConnectedReductive A.group → ∀ c : F, c ≠ 0 →
      BoundedOrbits A.group
        {y | ∃ X, ToralRegular X ∧ y ∈ stableToralClass A.pin X ∧ ToralIntegral A c X}

/-- The toral cutoffs and the compactness of integral toral classes give the bounded
support comparison for both orientations of every Levi triple. -/
def NonstandardBoundsReductionStatement : Prop :=
  ToralCutoffStatement → ToralCompactnessStatement → NonstandardBoundsStatement

end Langlands.Endoscopy.LieTrace
