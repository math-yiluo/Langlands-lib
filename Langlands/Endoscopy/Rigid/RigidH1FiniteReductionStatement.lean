import Langlands.Endoscopy.Rigid.CohomologyStatement
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteStatement

/-! # Reduction of Kaletha's Lemma 3.4 to Borel–Serre for inner forms -/

namespace Langlands.Endoscopy.Rigid

universe u

/-- Kaletha 2016, Lemma 3.4, from the finiteness of Galois cohomology of inner forms
(Borel–Serre): if `LocalDuality.InnerFormH1FiniteStatement` holds then `H¹(u → W, Z → G)` is
finite, i.e. `RigidH1FiniteStatement` holds. -/
def RigidH1FiniteReductionStatement : Prop :=
  LocalDuality.InnerFormH1FiniteStatement.{u} → RigidH1FiniteStatement.{u}

end Langlands.Endoscopy.Rigid
