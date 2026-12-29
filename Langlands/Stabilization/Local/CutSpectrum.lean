import Langlands.Stabilization.Local.LeviPeak
import Mathlib.Analysis.Fourier.Convolution

/-! # Recovering the selected spectrum from compact height cutoffs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace ContDiff FourierTransform
open Langlands.Global Langlands.GroupScheme

namespace Langlands.Stabilization.Local.CutSpectrum
open Spectral LeviPeak

/-- Sum the terms with the same pair of spectral labels. -/
def selected {I J A : Type} (l : I → J) (g : I → A → ℂ) (j : J) (p : A) : ℂ :=
  ∑' i : {i // l i = j}, g i.val p

/-- A compact spectral identity with the convolution against the
transformed cutoff determines the selected spectra of an almost compact
test. The extra integrability of inverse transforms is only per label. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F M} (L : AdelicDiscreteModel D)
    (K : AdelicLevels F M) (V : Finset (FinitePlace F)) (h : Cut L),
    (∀ X, ContDiff ℝ ∞ (h.b X)) →
    ∀ {I : Type} [Countable I] (l : I → Labels D K V) (g : I → L.A → ℂ),
      (∀ i, Continuous (g i)) → (∀ i, Integrable (g i)) →
      Summable (fun i => ∫ p, ‖g i p‖) →
      (∃ w : I → ℝ, Summable w ∧ ∀ i p, ‖g i p‖ ≤ w i) →
      (∀ (j : Labels D K V) X p,
        L.value K V j.1 j.2 (h.test X) p = ∫ u, selected l g j u * 𝓕 (h.b X) (p - u)) →
      let t := selected l g
      (∀ j, Continuous (t j) ∧ Integrable (t j) ∧ Continuous (height h j) ∧
        𝓕⁻ (t j) = height h j ∧ ∀ X,
          HasSum (fun i : {i // l i = j} => 𝓕⁻ (g i.val) X) (height h j X)) ∧
      Summable (fun j => ∫ p, ‖t j p‖) ∧
      (∀ X, HasSum (fun j : Labels D K V => height h j X) (∑' i, 𝓕⁻ (g i) X)) ∧
      ((∀ i, Integrable (𝓕⁻ (g i))) →
        (∀ j, Summable (fun i : {i // l i = j} => ∫ X, ‖𝓕⁻ (g i.val) X‖)) →
        (∀ j : Labels D K V, Integrable (height h j)) ∧
        (∀ j, frequency h j = t j) ∧ Absolute h K V ∧
        (∀ p, HasSum (fun j : Labels D K V => frequency h j p) (∑' i, g i p)) ∧
        HasSum (fun j : Labels D K V => ∫ p, frequency h j p) (∑' i, ∫ p, g i p))

#check selected
#check Statement

end Langlands.Stabilization.Local.CutSpectrum
