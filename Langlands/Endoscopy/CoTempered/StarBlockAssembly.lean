import Langlands.Endoscopy.Parameter.DirectSumL
import Langlands.Endoscopy.Parameter.ParityComparisonStatement

/-! # Assembly of tempered blocks for the shortened parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Matrix Parameter.LocalKind
universe u

/-- With common parity, the block sum has that parity and the expected
trace and determinant. The explicit sign test also covers the empty sum. -/
def StarBlockAssemblyStatement : Prop :=
  DirectSumLStatement.{u} → ParityMatrixStatement.{u} →
  ∀ {V : Type u} [Group V] [TopologicalSpace V] {r N : ℕ} {n : Fin r → ℕ}
    (D : ConjugationData (ASource nonarchimedean V)) (ε : ℂ), (ε = 1 ∨ ε = -1) →
  ∀ A : ∀ i, ARep nonarchimedean V (n i), (∀ i, TemperedA (A i)) →
    (∀ i, HasParity D (A i).val ε) → (∑ i, n i) = N →
  ∃ Φ : ARep nonarchimedean V N, TemperedA Φ ∧ HasParity D Φ.val ε ∧
    (∀ z, trace (Φ.val z).val = ∑ i, trace ((A i).val z).val) ∧
    ∀ z, det (Φ.val z).val = ∏ i, det ((A i).val z).val

end Langlands.Endoscopy.CoTempered
