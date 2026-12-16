import Langlands.Representation.Hecke.UnitaryCounterexample
import Langlands.GroupScheme.Examples.QuasiSplitUnitaryRationalMatricesProof
import Langlands.BruhatTits.SpecialCompact.RankOneRootSpecialVertexProof
import Langlands.BruhatTits.Cartan.RamifiedQuadraticTransversalProof
import Langlands.LocalField.Examples.DyadicCyclotomicProof

/-! # The ramified counterexample to unrestricted Hecke subalgebra finiteness -/

namespace Langlands.Hecke

/-- The ramified unitary plane violates the unrestricted assertion for the generated algebra. -/
theorem renardIwahoriHeckeSubalgebraRefutation : RenardIwahoriHeckeSubalgebraRefutationStatement :=
  UnitaryCongruence.refutation_of_inputs GroupScheme.QuasiSplitUnitary.rationalMatrices
    BruhatTits.SpecialCompact.rankOneRootSpecialVertex BruhatTits.Cartan.ramifiedQuadraticTransversal
    LocalField.DyadicCyclotomic.normCongruence

end Langlands.Hecke
