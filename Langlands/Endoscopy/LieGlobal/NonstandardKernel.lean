import Langlands.Endoscopy.Nonstandard.UnitTransfer
import Langlands.Endoscopy.LieKernel.Analysis

/-! # Nonstandard comparison at the prescribed local field -/

namespace Langlands.Endoscopy.LieGlobal

open Weighted Nonstandard LieKernel HarmonicAnalysis

/-- The pointwise comparison at every characteristic-zero nonarchimedean local
field. Each ordered triple uses its own compatible pair of kernels. -/
def NonstandardKernels : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] {A B : DiagramPinned F K} (T : Triple A B)
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel A.group ψ) (Q : Kernel B.group ψ),
    NonstandardCompatible T.toLeviTriple P Q → NonstandardComparison T.toLeviTriple P Q

/-- From the rank-uniform nonstandard Lie unit identity to the local kernel
identities with no largeness or unramifiedness hypothesis at the target. -/
def NonstandardKernelStatement : Prop :=
  NonstandardUnitStatement → NonstandardKernels

end Langlands.Endoscopy.LieGlobal
