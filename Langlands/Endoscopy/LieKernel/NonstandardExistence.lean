import Langlands.Endoscopy.LieKernel.Analysis

/-! # Compatible Fourier kernels for nonstandard triples -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis Nonstandard
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

/-- For any fixed ambient measures, choose compatible kernels with self-dual
additive measures in the exponential charts of all regular centralizers. -/
def NonstandardExistenceStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] {A B : DiagramPinned F K} (T : LeviTriple A B)
    (dg : AmbientHaar A) (dh : AmbientHaar B) (ψ : UnitaryAdditiveCharacter F),
    ∃ (P : Kernel A.group ψ) (Q : Kernel B.group ψ),
      P.dg = dg ∧ Q.dg = dh ∧ NonstandardCompatible T P Q ∧
      (∀ x (hx : Regular A.group x),
        CartanExponential A.group x (P.dZ x) (P.measures x hx).dh) ∧
      (∀ y (hy : Regular B.group y),
        CartanExponential B.group y (Q.dZ y) (Q.measures y hy).dh)

end Langlands.Endoscopy.LieKernel
