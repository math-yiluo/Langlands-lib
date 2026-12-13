import Langlands.Global.Adelic
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormApproximation.FinitePlaces
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison

/-! # Absolute-value and adic completions of a number field -/

noncomputable section

namespace Langlands.ClassFieldTheory.Global.Artin

open IsDedekindDomain NumberField Langlands.Global

variable {K : Type*} [Field K] [NumberField K] (v : Langlands.Global.FinitePlace K)

/-- The absolute-value model of the completion as the finite adelic coordinate. -/
abbrev adicComparison : (HeightOneSpectrum.adicAbv K v).Completion ≃+* FiniteCompletion K v :=
  finitePlaceCompletionRingEquiv v

theorem continuous_adicComparison : Continuous (adicComparison v) :=
  (finitePlaceCompletionContinuousMulEquiv v).continuous

theorem continuous_adicComparison_symm : Continuous (adicComparison v).symm :=
  (finitePlaceCompletionContinuousMulEquiv v).symm.continuous

theorem adicComparison_mem_integers_iff (x : (HeightOneSpectrum.adicAbv K v).Completion) :
    adicComparison v x ∈ v.adicCompletionIntegers K ↔ ‖x‖ ≤ 1 :=
  (finitePlaceCompletionRingEquiv_mem_integers_iff v x).trans
    (finitePlaceCompletion_mem_integers_iff_norm_le_one (HeightOneSpectrum.adicAbv K v)
      (HeightOneSpectrum.isNonarchimedean_adicAbv K v) x)

theorem adicComparison_algebraMap (a : K) :
    adicComparison v (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion a) =
      algebraMap K (FiniteCompletion K v) a := by
  rw [adicComparison, finitePlaceCompletionRingEquiv_toCompletion, FinitePlace.embedding_apply]
  rfl

end Langlands.ClassFieldTheory.Global.Artin
