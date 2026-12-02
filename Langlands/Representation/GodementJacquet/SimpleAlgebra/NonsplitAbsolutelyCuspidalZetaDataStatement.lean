import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaData
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Irreducible

/-! # Zeta data of the absolutely cuspidal representations of a non-split simple algebra

The proposition `NonsplitAbsolutelyCuspidalZetaDataStatement` asserts the zeta data
`HasSimpleZetaData` (consequences of the assertions (1), (2) and (4) of Godement–Jacquet 1972,
Theorem 3.3: convergence, rational continuation and the functional equation) for the
irreducible admissible absolutely cuspidal representations `π` of `Bˣ`, where `B` is a central simple
algebra of degree `n` over a finite extension `F` of `ℚ_p` that is not isomorphic to `M_n(F)`.
This is the case proved in §4 (`B` a division algebra, where the condition `IsAbsolutelyCuspidal`
is vacuous and every admissible irreducible representation is absolutely cuspidal in
Godement–Jacquet's sense) and §5 (absolutely cuspidal representations of `GL_m(D)`, `m > 1`) of
Godement–Jacquet. The module states the proposition and contains no proof. -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open Langlands.HarmonicAnalysis

/-- **Zeta data of absolutely cuspidal representations of a non-split simple algebra**
(Godement–Jacquet 1972, §§4–5). Let `F` be a finite extension of `ℚ_p` with a local-field
topology `TF`, residue cardinality `q` and normalized absolute value `|·|`, let `B` be a central
simple `F`-algebra of dimension `n²` with no `F`-algebra isomorphism to `M_n(F)`, with its
module topology and Borel σ-algebra, and let `ψ` be a nontrivial unitary additive character of
`F`. Every irreducible admissible representation `π` of `Bˣ` that is absolutely cuspidal
(`IsAbsolutelyCuspidal`) has zeta data (`HasSimpleZetaData q |·| n ψ π`). -/
def NonsplitAbsolutelyCuspidalZetaDataStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{0} p) (TF : F.TopologicalData),
    letI : TopologicalSpace F.Carrier := TF.topology
    ∀ (n : ℕ) (B : Type) [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B],
      Algebra.IsCentral F.Carrier B → IsSimpleRing B → Module.finrank F.Carrier B = n ^ 2 →
      IsEmpty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier) →
      letI : TopologicalSpace B := moduleTopology F.Carrier B
      letI : MeasurableSpace B := borel B
      ∀ (ψ : UnitaryAdditiveCharacter F.Carrier)
        (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ Bˣ V),
        Langlands.IsAdmissible π → π.IsIrreducible → IsAbsolutelyCuspidal F.Carrier π →
        HasSimpleZetaData TF.residueCardinality TF.normalizedAbs n ψ π

end Langlands.GodementJacquet.SimpleAlgebra
