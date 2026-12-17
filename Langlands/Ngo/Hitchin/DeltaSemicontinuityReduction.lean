import Langlands.Ngo.Hitchin.DeltaSemicontinuity
import Langlands.Ngo.Hitchin.DeltaConstancy

/-!
# 5.6.2 and 5.6.5 as consequences of Lemmas 5.6.1 and 5.6.3

Ngô, *Le lemme fondamental pour les algèbres de Lie*, 5.6.2 and 5.6.5 (printed pp. 100–101).
Ngô deduces the decrease of `δ` along the strata, and the closedness of the loci where `δ` is
large, from the constancy of `δ` on the strata (Lemme 5.6.1) and the lower semicontinuity of the
abelian rank of a smooth commutative group scheme (Lemme 5.6.3).
-/

universe u v w z

namespace Langlands.Ngo.Hitchin

/-- Ngô, 5.6.2 and 5.6.5, deduced from Lemmes 5.6.3 and 5.6.1: the semicontinuity of the
Chevalley ranks of smooth commutative group schemes over schemes in universe `u`, together with
the extension invariance of `cameralDelta` and its constancy on the normalization strata in the
setting of `DeltaConstantOnStrataStatement`, imply `DeltaAntitoneOnStrataStatement` in the same
universes. -/
def DeltaAntitoneOnStrataReduction : Prop :=
  Langlands.AbelianScheme.ChevalleyRankSemicontinuityStatement.{u} →
    DeltaConstantOnStrataStatement.{u, v, w, z} → DeltaAntitoneOnStrataStatement.{u, v, w, z}

end Langlands.Ngo.Hitchin
