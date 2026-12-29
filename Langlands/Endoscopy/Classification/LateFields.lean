import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationCenter

/-! # Distinguished completions for the late globalization -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura Langlands.Shimura.FiniteUnitary
open NumberField (IsTotallyReal IsTotallyComplex)
open scoped FiniteExtension

/-- The totally real base works for the ordinary case and admits a CM
extension for any quadratic local datum. The finite places in `S` can be
made split in that extension. -/
def LateFieldsStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F],
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K)
      (u : FinitePlace K) (α : F ≃+* FiniteCompletion K u),
      Continuous α ∧ Continuous α.symm ∧
      ∀ (Q : Type) [Field Q] [Algebra F Q] [Algebra.IsQuadraticExtension F Q]
        [TopologicalSpace Q] [T2Space Q] [IsTopologicalAddGroup Q] [ContinuousSMul F Q]
        (c : AlgebraInvolution F Q), (∃ x, c x ≠ x) →
        ∀ (S : Finset (FinitePlace K)), u ∉ S →
        ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsTotallyComplex E)
          (_ : Algebra K E) (_ : Algebra.IsQuadraticExtension K E)
          (w : FinitePlacesAbove E u) (hw : ∀ p : FinitePlacesAbove E u, p = w)
          (β : Q ≃+* FiniteCompletion E w.val),
          Continuous β ∧ Continuous β.symm ∧
          (∀ x : F, β (algebraMap F Q x) = algebraMap _ _ (α x)) ∧
          (∀ x, β (c x) = uniquePlaceCompletionAutEquiv w hw (cmConjugation K E) (β x)) ∧
          ∀ v ∈ S, IsSplitPlace K E v

end Langlands.Endoscopy.Classification
