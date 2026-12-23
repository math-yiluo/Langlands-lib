import Langlands.Endoscopy.LieKernel.Analysis

/-! # Change of Fourier data for a nonstandard triple -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis Nonstandard
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

/-- Invariance for a fixed triple. A corresponding pair suffices for the two
changes of Weil index to agree. -/
def NonstandardChangeStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] {A B : DiagramPinned F K} (T : LeviTriple A B)
    (ψ ψ' : UnitaryAdditiveCharacter F)
    (P : Kernel A.group ψ) (Q : Kernel B.group ψ)
    (P' : Kernel A.group ψ') (Q' : Kernel B.group ψ'),
    NonstandardCompatible T P Q → NonstandardCompatible T P' Q' →
    (NonstandardComparison T P Q ↔ NonstandardComparison T P' Q') ∧
    ((∃ z w, T.Corresponds z w) → P'.gamma * Q.gamma = P.gamma * Q'.gamma)

end Langlands.Endoscopy.LieKernel
