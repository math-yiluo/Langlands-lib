import Langlands.Endoscopy.Parameter.BlockRealization
import Langlands.Endoscopy.CoTempered.StarTwistRigidity
import Langlands.Endoscopy.CoTempered.StandardParameter

/-! # Support of strings on the norm diagonal -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical Matrix
universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

/-- One Weil label and an integral string of exponents spaced by two,
with the shifts measured in powers of the half-norm. -/
structure StarWeightString where
  base : IrreducibleBasis.{u,0} (weilSubgroup F E)
  mid : ℤ
  len : ℕ+

variable {F E}

def StarWeightString.value (b : StarWeightString F E) (w : weilSubgroup F E) : ℂ :=
  ((artinNorm F E).half w : ℂ) ^ b.mid * traceFunction (representative b.base) w *
    Matrix.trace (GlobalGL.arthurHom b.len ((artinNorm F E).diagonal w)).val

/-- Character equality with an effective remainder forces containment of
the bounded Weil labels of the displayed summands. -/
def StarWeightSupportStatement : Prop :=
  StarTwistRigidityStatement.{u} →
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (s t : Multiset (StarWeightString F E)) (v : Multiset (Piece F E)),
    (∀ b ∈ s, StarBoundedCharacter b.base) → (∀ b ∈ t, StarBoundedCharacter b.base) →
    (∀ w, (s.map fun b => b.value w).sum = (t.map fun b => b.value w).sum +
      (v.map fun y => character y.2 (w,(artinNorm F E).diagonal w)).sum) →
    ∀ b ∈ t, ∃ a ∈ s, a.base = b.base

end Langlands.Endoscopy.CoTempered
