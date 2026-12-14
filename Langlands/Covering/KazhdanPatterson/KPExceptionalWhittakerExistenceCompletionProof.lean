import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceCompletionReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueNonvanishingKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionProof
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceKernelGlobalizationProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Covering.KazhdanPatterson.KPThetaLocalWhittakerProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerInverseSymbolProof
import Langlands.Covering.KazhdanPatterson.KPNumberFieldCoverTopologyProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationProof
import Langlands.Global.Factors.HeckeCompletedLFunctionExistenceProof

/-!
# Corollary II.2.6 of Kazhdan–Patterson at finite completions

The inputs of `kpExceptionalWhittakerExistenceCompletion_of_inputs` include
Theorem I.3.5 (`kpExceptionalWhittakerDimension`), the globalization of
the finite-place kernel characters (`kpFinitePlaceKernelGlobalization`), the local components of
exceptional characters (`kpExceptionalLocalComponent`), the local Whittaker functionals of theta
forms (`kpThetaLocalWhittaker`), the passage to the inverse symbol
(`kpExceptionalWhittakerInverseSymbol`), the adelic cover topologies
(`kpNumberFieldCoverTopology`), the globalization of local exceptional characters
(`kpExceptionalGlobalization`), continuation on compact-finite sections
(`kpEisensteinContinuationKFinite`) and the completed Hecke `L`-functions
(`Langlands.Global.heckeCompletedLFunctionExistence_proof`).

`kpExceptionalResidueKFinite` gives the compact-finite residue properties.
`kpExceptionalGlobalKernelKFinite` gives local factorization and, with the nonvanishing of the long
intertwiner, nonvanishing of residues. These imply the finite-place isotypy of Theorem II.2.1.
Together with the residue properties and `kpThetaSphericalWhittakerRankOneKFinite`,
this isotypy gives semilocal rank one and hence the criteria of Theorem II.2.5.
-/

namespace Langlands.KazhdanPatterson

universe u

/-- Corollary II.2.6 of Kazhdan–Patterson at the finite completions of a totally imaginary
number field containing the `n`-th roots of unity, from the compact-finite version of
Theorem II.2.5. -/
theorem kpExceptionalWhittakerExistenceCompletion :
    KPExceptionalWhittakerExistenceCompletionStatement.{u} := by
  have h21 : KPThetaFiniteComponentKFiniteStatement.{u} :=
    kpThetaFiniteComponentKFiniteReduction
      (kpExceptionalResidueLocalFactorizationKFinite_of_inputs kpExceptionalGlobalKernelKFinite
        kpEisensteinContinuationKFinite)
      (kpExceptionalResidueNonvanishingKFiniteReduction kpExceptionalGlobalKernelKFinite
        kpEisensteinContinuationKFinite kpExceptionalLongIntertwinerNonvanishingKFinite)
  have h25 : KPThetaWhittakerCriteriaKFiniteStatement.{u} :=
    kpThetaWhittakerCriteriaKFinite_of_inputs h21 kpExceptionalResidueKFinite
      (kpThetaSemilocalWhittakerRankOneKFinite_of_inputs h21 kpExceptionalResidueKFinite
        kpThetaSphericalWhittakerRankOneKFinite)
  exact kpExceptionalWhittakerExistenceCompletion_of_inputs h25 kpExceptionalWhittakerDimension
    kpExceptionalResidueKFinite
    kpEisensteinContinuationKFinite h21 kpFinitePlaceKernelGlobalization kpNumberFieldCoverTopology
    kpExceptionalGlobalization kpExceptionalLocalComponent kpThetaLocalWhittaker
    Langlands.Global.heckeCompletedLFunctionExistence_proof kpExceptionalWhittakerInverseSymbol

end Langlands.KazhdanPatterson
