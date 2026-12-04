import Langlands.Covering.KazhdanPatterson.KPJacquetAdmissibilityStatement
import Langlands.Covering.KazhdanPatterson.KPCoverIwahoriContraction
import Langlands.Representation.Aubert.General.JacquetAdmissibility
import Langlands.Representation.Exponents.ArbitraryParabolicJacquetAdmissibilityReduction

/-! # Proof of admissibility of Jacquet modules on the locally split cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (trivialRadicalCharacter)

attribute [local instance] trivialCoefficientAction

universe u v

/-- Jacquet's admissibility theorem for the normalized Jacquet module on each
covered standard Levi of a locally split cover of `GL_r`. -/
theorem kpJacquetAdmissibility : KPJacquetAdmissibilityStatement.{u, v} := by
  intro F _ _ _ _ r n σ D hn B T A hA
  let := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  obtain ⟨g, -, hbasis⟩ := kpCover_hasOppositeIwahoriContractionBasis σ D hn B
  exact Aubert.General.isAdmissible_normalizedJacquetFunctor_obj_of_iwahoriContraction
    T.U T.M (kpOppositeParabolicTriple σ D hn B).U T.closed_U T.normalizes
    hbasis.hasIwahoriContractionBasis A hA

end Langlands.KazhdanPatterson
