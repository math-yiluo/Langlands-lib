import Langlands.AllFieldBZ.Representation.Jacquet.Parabolic
import Langlands.Representation.Exponents.Jacquet
import Langlands.Representation.Classification.Tempered

/-! # The weak Jacquet criterion over nonarchimedean local fields -/

namespace Langlands.AllFieldBZ.Classification

open MeasureTheory

/-- Bounds on all smooth generalized exponents of all standard upper
normalized Jacquet modules, on the closed contracting chambers. -/
def WeakJacquetBounds {F : LocalFieldPackage.{0}} (T : F.TopologicalData)
    {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) : Prop :=
  letI := T.topology
  ∀ (B : GeneralLinear.BlockShape n) (χ : (Fin B.length → F.Carrierˣ) →* ℂˣ),
    IsOpen (χ.ker : Set (Fin B.length → F.Carrierˣ)) →
    IsGeneralizedEigencharacter ((T.normalizedJacquet B ρ).comp
      (B.blockScalarLevi F.Carrier)) χ →
    ∀ a : Fin B.length → F.Carrierˣ,
      Monotone (fun i => T.normalizedAbs (a i : F.Carrier)) → ‖(χ a : ℂ)‖ ≤ 1

/-- For an admissible representation with unitary scalar action, analytic
 temperedness modulo the center is equivalent to the weak Jacquet bounds. -/
def GLTemperedExponentCriterionStatement : Prop :=
  ∀ (F : LocalFieldPackage.{0}) (T : F.TopologicalData) (n : ℕ), 0 < n →
    letI := T.topology
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (ω : F.Carrierˣ →* ℂˣ),
      IsAdmissible ρ → (∀ a, ‖(ω a : ℂ)‖ = 1) →
      (∀ a v, ρ (GeneralLinear.scalar a) v = (ω a : ℂ) • v) →
      let G := GeneralLinear n F.Carrier
      letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
      (∀ (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure],
        IsTemperedModCenter ρ μ) ↔ WeakJacquetBounds T ρ

end Langlands.AllFieldBZ.Classification
