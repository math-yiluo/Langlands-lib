import Langlands.TraceFormula.TwistedDiscrete.EllipticRows

/-! # Height derivatives and frequency masses -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.HeightDecay

universe u

/-- The integrated height derivative estimate with the constants of
`fourier_le_heightBound` and the normalization of `Datum.splitTest`. -/
def bound {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] {hM : IsConnectedReductive M} {A : Type u}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (B : Datum hM A) (d : ℕ) (f : CompactTest F M) : ℝ :=
  2 ^ d * ((∫ g, B.heightDerivative f.val 0 g ∂Measure.haar) + 2 ^ d *
    ∑ n ∈ Finset.range (d + 1), ∫ g, B.heightDerivative f.val n g ∂Measure.haar)

/-- A finite number of height derivatives controls the integrals of
partial Fourier masses for a sequence of compact pieces. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] {hM : IsConnectedReductive M} {A : Type u}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {r : ℕ} (_ : SmoothOfRelativeDimension r M.X.hom)
    (B : Datum hM A) (S : Slice B),
    (∀ (d : ℕ) (f : CompactTest F M) (p : A),
      S.frequencyMass f.val p ≤ bound B d f * ((1 + ‖p‖) ^ d)⁻¹) ∧
    ∀ (d : ℕ), Module.finrank ℝ A < d → ∀ f : ℕ → CompactTest F M,
    (∀ n ≤ d, Summable fun i => ∫ g, B.heightDerivative (f i).val n g ∂Measure.haar) →
    Summable (fun i => bound B d (f i)) ∧
    (∀ p, Summable fun i => S.frequencyMass (f i).val p) ∧
    Summable (fun i => ∫ p, S.frequencyMass (f i).val p) ∧
    (∑' i, ∫ p, S.frequencyMass (f i).val p) ≤
      (∑' i, bound B d (f i)) * ∫ p : A, ((1 + ‖p‖) ^ d)⁻¹

end Langlands.Stabilization.Local.HeightDecay
