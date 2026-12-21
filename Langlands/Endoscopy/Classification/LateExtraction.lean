import Langlands.Endoscopy.GlobalPacket.Epsilon
import Langlands.Endoscopy.ECR.Distribution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Extracting the unsigned local term of a restricted global trace comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket
open scoped Classical

universe u v j a

namespace Late
variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} (s : Blocks c) (k : ECR.Kind)

/-- Connected component group viewed inside the common quotient. In the
orthogonal dual groups take the image of the determinant kernel. -/
def components : Submodule (ZMod 2) s.family.Full :=
  match k with
  | .symplectic | .evenO => s.family.plus.map s.family.centralRelations.mkQ
  | .oddSO | .unitary => ⊤

/-- The global orbit coefficient, distinct from the local component index. -/
def orbitCount : ℕ :=
  match k with
  | .evenO => s.evenOrbitCount
  | _ => 1

/-- Coefficients on a common family of auxiliary characters. The variable
`y` has already been shifted so that zero gives the unsigned local term.
The spectral support can depend on the distinguished test. -/
structure Slice (Test : Type v) (Label : Type j) (Aux : Type a) where
  roots : PairFactors s
  signs : roots.Signs
  trace : Label → Aux → ℂ
  chosen : AddChar (components s k) ℂ → Label
  main : Test → Label →₀ ℂ
  proper : Test → Aux → ℂ
  auxiliary : components s k → Label →₀ ℂ
  distinguished : components s k → Test → ℂ

namespace Slice
variable {s k} {Test : Type v} {Label : Type j} {Aux : Type a}
    (R : Slice s k Test Label Aux)

/-- Restriction of the global pair-factor character. -/
def epsilon : AddChar (components s k) ℂ :=
  R.signs.epsilon.compAddMonoidHom (components s k).subtype.toAddMonoidHom

/-- Common normalization of the component sum. -/
def scalar : ℂ := (orbitCount s k : ℂ) * (Nat.card (components s k) : ℂ)⁻¹

/-- The restricted comparison on product tests, before removing the proper
spectral terms. All auxiliary characters are evaluated on the same test. -/
def Compared : Prop :=
  letI := Fintype.ofFinite (components s k)
  ∀ f, Finsupp.linearCombination ℂ R.trace (R.main f) + R.proper f =
    scalar (s := s) (k := k) • ∑ y : components s k,
      (R.epsilon y * R.distinguished y f) • Finsupp.linearCombination ℂ R.trace (R.auxiliary y)

/-- The aggregate coefficient required from the selected positive-sign
auxiliary terms. The desired character is indexed by its inverse. -/
def Prescribed : Prop :=
  ∀ (ξ : AddChar (components s k) ℂ) y,
    R.auxiliary y (R.chosen ξ) = (R.epsilon⁻¹ * ξ) y

/-- Fourier coefficients of the distinguished factor after auxiliary
coefficient extraction. The global orbit count is retained on the right. -/
def Coefficients : Prop :=
  letI := Fintype.ofFinite (components s k)
  ∀ (ξ : AddChar (components s k) ℂ) f,
    R.main f (R.chosen ξ) = scalar (s := s) (k := k) *
      ∑ y : components s k, ξ y * R.distinguished y f

/-- Summing the Fourier coefficients gives the value at the identity of
the shifted component variable. -/
def Unsigned : Prop :=
  ∀ f, (∑ ξ : AddChar (components s k) ℂ, R.main f (R.chosen ξ)) =
    (orbitCount s k : ℂ) * R.distinguished 0 f

end Slice
end Late

/-- Coefficient extraction in a single Hecke fibre for the two families
of global comparison formulas. -/
def LateExtractionStatement : Prop :=
  ∀ {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} (s : Blocks c) (k : ECR.Kind)
    {Test : Type v} {Label : Type j} {Aux : Type a} (R : Late.Slice s k Test Label Aux),
    LinearIndependent ℂ R.trace → R.Prescribed → R.Compared → (∀ f, R.proper f = 0) →
      R.Coefficients ∧ R.Unsigned

end Langlands.Endoscopy.Classification
