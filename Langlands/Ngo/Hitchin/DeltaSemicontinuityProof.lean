import Langlands.Ngo.Hitchin.DeltaSemicontinuityReductionProof
import Langlands.Ngo.Hitchin.DeltaConstancyProof
import Langlands.AbelianScheme.ChevalleyRankSemicontinuityProof

/-!
# Ngô 5.6.2 and 5.6.5: `δ` is upper semicontinuous and antitone on the normalization strata

Ngô, *Le lemme fondamental pour les algèbres de Lie*, 5.6.2 and 5.6.5 (printed pp. 100–101).
The theorem `deltaAntitoneOnStrataReduction` derives `DeltaAntitoneOnStrataStatement` from
Lemme 5.6.3 (`ChevalleyRankSemicontinuityStatement`, proved as `chevalleyRankSemicontinuity`)
and Lemme 5.6.1 (`DeltaConstantOnStrataStatement`, proved as `deltaConstantOnStrata`). This file
applies it to those two proofs.
-/

universe u v w z

namespace Langlands.Ngo.Hitchin

/-- Ngô, 5.6.2 and 5.6.5: given a smooth commutative group scheme over the pointed base whose
geometric abelian rank plus `δ` is a constant `n`, every set `{y | m ≤ δ y}` of the pointed base
is closed and every `{y | δ y = m}` is locally closed, and for every radicial stratification of
the pointed space of simultaneous normalizations, `δ` is the stratum label followed by an
antitone function of the strata. -/
theorem deltaAntitoneOnStrata : DeltaAntitoneOnStrataStatement.{u, v, w, z} :=
  deltaAntitoneOnStrataReduction
    Langlands.AbelianScheme.chevalleyRankSemicontinuity deltaConstantOnStrata

end Langlands.Ngo.Hitchin
