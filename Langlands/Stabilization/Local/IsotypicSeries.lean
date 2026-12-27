import Langlands.TraceFormula.TwistedDiscrete.CountedDiscreteSpectrum

/-! # Absolute convergence before grouping the isotypic components -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis.OperatorIdeals Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Local.IsotypicSeries

universe u v

/-- Compress the normalized operator on one compact test to a closed subspace. -/
def block {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] {hM : IsConnectedReductive M} {A : Type u}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (B : Datum hM A) {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ρ : Representation ℂ (AdelicGroupPoints F M) E}
    (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
    (U : E ≃ₗᵢ[ℂ] E) (W : Submodule ℂ E) [CompleteSpace W] (f : CompactTest F M) (p : A) : ℂ :=
  operatorTrace (Slice.compressedTest (B := B) f.integrable hρ hm (fun _ : Unit => W) U () p)

/-- Joint convergence on the isotypic components of a counted discrete action.
One conull set of frequencies works for all selections of components. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] {hM : IsConnectedReductive M} {A : Type u}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {d : ℕ} {hs : SmoothOfRelativeDimension d M.X.hom}
    (B : Datum hM A) {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ρ : Representation ℂ (AdelicGroupPoints F M) E}
    (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
    (U : E ≃ₗᵢ[ℂ] E) (_ : CountedDiscreteSpectrum hs ρ) (S : Slice B)
    (K : OpenSubgroup (FiniteAdelicGroupPoints F M)) (f : ℕ → CompactTest F M),
    (∀ x y, ρ (B.lift x) y = y) → IsCompact (K : Set (FiniteAdelicGroupPoints F M)) →
    (∀ i, ∀ k ∈ finiteLevel K, ∀ a, (f i).val (k * a) = (f i).val a) →
    (∀ n (X : Fin n → smoothModel F d) (m : ℕ), Summable fun i =>
      ∫ p, S.frequencyMass (((ellipticTest hs X)^[m]) (f i)).val p) →
    let J := isotypicParts ρ hρ
    let t := fun b : ↥J × ℕ => block B hρ hm U b.1.val (f b.2)
    let r := fun (j : ↥J) (p : A) => ∑' i, t (j, i) p
    let q := fun (s : Set ↥J) (i : ℕ) => block B hρ hm U (selectedSpan s) (f i)
    AbsoluteTraces t ∧ AbsoluteTraces r ∧
    (∀ s : Set ↥J, ∀ i p, HasSum (fun j : ↥s => t (j.val, i) p) (q s i p)) ∧
    ∀ᵐ p : A, Summable (fun b => ‖t b p‖) ∧
      ∀ s : Set ↥J, HasSum (fun j : ↥s => r j.val p) (∑' i, q s i p)

end Langlands.Stabilization.Local.IsotypicSeries
