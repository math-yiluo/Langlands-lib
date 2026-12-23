import Langlands.Endoscopy.LieTrace.Transfer
import Langlands.Endoscopy.LieKernel.Analysis

/-! Transfer of arbitrary Lie algebra tests from the nonstandard Fourier kernel identity. -/

namespace Langlands.Endoscopy.LieTrace
open HarmonicAnalysis LieKernel Nonstandard Weighted

/-- Both directions of normalized transfer, for fixed compatible measures. -/
def NonstandardImplicationStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (T : LeviTriple A B) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel A.group ψ) (Q : Kernel B.group ψ),
    NonstandardCompatible T P Q → NonstandardComparison T P Q →
      Converges P ∧ Converges Q ∧ NormalizedTransfer T P Q

end Langlands.Endoscopy.LieTrace
