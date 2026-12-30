import Langlands.Endoscopy.Data.Basic

/-! # The multiplier in ordinary Langlands–Shelstad equivalence -/

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

open scoped Pointwise

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

variable {W : Type u} [Group W] [TopologicalSpace W] {L : Generic.MatrixLGroup W}

/-- The identity component of the centralizer of the image of the entire
endoscopic extension in the ambient dual group, LS §1.2(iii). -/
def extensionCentralizerComponent (E : StandardEndoscopicDatum L) : Set (ComplexGL L.untwisted.n) :=
  connectedComponentIn {c | c ∈ L.untwisted.dual ∧ ∀ p ∈ E.group, c * p.1 = p.1 * c} 1

/-- Dual-side conditions (ii) and (iii) of LS §1.2 in the ordinary matrix
presentation where the extension maps are inclusions. -/
def IsLSEquivalence (D E : StandardEndoscopicDatum L) (x : ComplexGL L.untwisted.n) : Prop :=
  x ∈ L.untwisted.dual ∧
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.untwisted.n) W x) • D.group = E.group ∧
    ∃ z ∈ Data.center L.untwisted.toMatrixLGroup,
      ∃ c ∈ extensionCentralizerComponent E, x * D.s * x⁻¹ = z * (c * E.s)

end Langlands.Endoscopy.TransferFactor.Weil
