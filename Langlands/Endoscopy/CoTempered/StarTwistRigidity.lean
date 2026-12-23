import Langlands.Endoscopy.Parameter.WeilArthurBlock
import Langlands.Endoscopy.Parameter.WeilTrace
import Langlands.LocalFactor.BrauerKernel.Trace

/-! # Half-norm twists of Weil classes detected by bounded characters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Parameter Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical Matrix
universe u

/-- A positive multiple of a character is realized on a bounded matrix group.
The multiple allows one to use the entire restriction of an Arthur block. -/
def StarBoundedCharacter {G : Type u} [Group G] [TopologicalSpace G]
    (b : IrreducibleBasis.{u,0} G) : Prop :=
  ∃ (n k : ℕ+) (r : G →* ComplexGL n), BoundedOnWeil r ∧
    ∀ w, Matrix.trace (r w).val = (k.val : ℂ) * traceFunction (representative b) w

/-- Equality after half-norm twists detects both the exponent and the
underlying bounded class, allowing different multiplicities. -/
def StarTwistRigidityStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (b c : IrreducibleBasis.{u,0} (weilSubgroup F E)),
    StarBoundedCharacter b → StarBoundedCharacter c → ∀ i j : ℤ,
    twistBasisEquiv ((artinNorm F E).halfCharacter ^ i) b =
      twistBasisEquiv ((artinNorm F E).halfCharacter ^ j) c → b = c ∧ i = j

end Langlands.Endoscopy.CoTempered
