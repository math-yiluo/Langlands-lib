import Langlands.Endoscopy.Nonstandard.UnitTransfer
import Langlands.Endoscopy.Weighted.FiniteExceptions
import Langlands.Global.FiniteCompletionIntegers

/-! # Simultaneous nonstandard unit identities away from a prescribed place -/

noncomputable section
namespace Langlands.Endoscopy.LieGlobal

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted Nonstandard
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory Langlands.Global
open scoped _root_.CategoryTheory.MonObj ValuativeRel

attribute [local instance] pointTopology pointMeasurable

/-- Transfer of both hyperspecial indicators for every triple in the specified
rank range whose signed-root scales belong to the indicated finite set. -/
def NonstandardUnitsAt (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) (scales : Finset ℚ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (T : Triple A B),
    Module.finrank ℤ A.datum.X ≤ n → Module.finrank ℤ B.datum.X ≤ n →
    (∀ i, T.b i ∈ scales) →
    ∀ (M₁ : IntegralModel ↥𝒪[F] F A.group) (M₂ : IntegralModel ↥𝒪[F] F B.group),
      IsReductive M₁.group → IsReductive M₂.group →
      ∀ (dg : AmbientHaar A) (dh : AmbientHaar B),
        dg.val (M₁.integralPoints : Set (rationalPoints A.group)) = 1 →
        dh.val (M₂.integralPoints : Set (rationalPoints B.group)) = 1 →
        ∀ (f : LieTest A) (h : LieTest B),
          f.val = (hyperspecialLattice M₁).indicator 1 →
          h.val = (hyperspecialLattice M₂).indicator 1 →
          T.toLeviTriple.Matches dg dh f h

/-- The exceptional set includes the prescribed place and all supplied bad places.
It is chosen before any of the local triples, integral models or orbit parameters.
The scales and their reciprocals may be used in either direction. -/
def NonstandardAuxiliaryUnits : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (v₀ : FinitePlace k) (bad : Finset (FinitePlace k))
    (n L : ℕ) (scales : Finset ℚ), 0 ∉ scales →
    ∃ S : Finset (FinitePlace k), v₀ ∈ S ∧ bad ⊆ S ∧
      ∀ v : FinitePlace k, v ∉ S →
        letI := FiniteCompletion.valuativeRel v
        letI := FiniteCompletion.isNonarchimedeanLocalField v
        letI : CharZero (FiniteCompletion k v) := Algebra.charZero_of_charZero k _
        L < ringChar (LocalField.ResidueField (FiniteCompletion k v)) ∧
        (∀ b ∈ scales ∪ scales.image (·⁻¹), IsScaleUnit v b ∧
          RatPrimeUnit (ringChar (LocalField.ResidueField (FiniteCompletion k v))) b) ∧
        NonstandardUnitsAt (FiniteCompletion k v) n (scales ∪ scales.image (·⁻¹))

/-- The uniform local unit theorem implies the almost-everywhere input for
nonstandard globalization over number fields. -/
def NonstandardAuxiliaryUnitStatement : Prop :=
  NonstandardUnitStatement → NonstandardAuxiliaryUnits

end Langlands.Endoscopy.LieGlobal
