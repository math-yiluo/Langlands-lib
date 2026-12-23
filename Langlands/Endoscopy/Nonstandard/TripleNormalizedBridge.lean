import Langlands.Endoscopy.Nonstandard.TripleSumTransfer
import Langlands.Endoscopy.LieTrace.Transfer
import Langlands.Endoscopy.LieKernel.Analysis
import Langlands.Endoscopy.LieKernel.DiscriminantRatio
import Langlands.Endoscopy.LieKernel.CartanExponential

/-! # From normalized transfer for compatible kernels to stable sum transfer -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open Weighted HarmonicAnalysis

/-- If, for every nonstandard triple and all ambient Haar measures, some pair of
compatible kernels with these ambient measures satisfies normalized transfer,
then stable sums transfer for all matched measure families. The discriminant
ratio and the exponential comparison of centralizer measures are premises. -/
def TripleNormalizedBridgeStatement : Prop :=
  LieKernel.DiscriminantRatioStatement → LieKernel.CartanExponentialExistsStatement.{0} →
  (∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B),
    ∃ (ψ : UnitaryAdditiveCharacter F) (P : LieKernel.Kernel A.group ψ)
      (Q : LieKernel.Kernel B.group ψ),
      P.dg.val = dg.val ∧ Q.dg.val = dh.val ∧
      LieKernel.NonstandardCompatible T.toLeviTriple P Q ∧
      LieTrace.NormalizedTransfer T.toLeviTriple P Q) →
  TripleSumTransferStatement

end Langlands.Endoscopy.Nonstandard
