import Langlands.BaseChange.Unitary.SimilitudeMatrixModel
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixTopology
import Langlands.BaseChange.Unitary.SimilitudeLocalTopology
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Topology.LocallyProfiniteProof

/-!
# Topology of the similitude group and of its standard Levi subgroups

The similitude group of `SimilitudeModel` embeds as a closed subgroup in the finite product
`∏_w GL_n(B_w)` of general linear groups over nonarchimedean local fields. Hence it is
Hausdorff and second countable, so σ-compact, and being also locally compact and totally
disconnected it has a basis of open subgroups at the identity (van Dantzig). The same holds
for its closed standard Levi subgroups. Under the matrix models of the principal-series
Borel data, the Levi projection of the Borel is continuous and the unipotent radical is a
limit of compact subgroups.
-/

noncomputable section

open Topology

namespace Langlands.BaseChange.Unitary

/-- A Hausdorff, locally compact, totally disconnected topological group has a basis of
open subgroups at the identity (van Dantzig). -/
theorem nonarchimedeanGroup_of_totallyDisconnected {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] :
    NonarchimedeanGroup G := by
  refine ⟨fun U hU => ?_⟩
  obtain ⟨J, -, hJ⟩ :=
    ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
  exact ⟨J, hJ⟩

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

/-- The componentwise matrix realization is a closed embedding. -/
theorem isClosedEmbedding_toPi : IsClosedEmbedding C.toPi :=
  (ContinuousMulEquiv.piUnits (M := fun w => Matrix (Fin n) (Fin n) (C.unitary.B w))).toHomeomorph.isClosedEmbedding.comp
    C.isClosedEmbedding_matrixUnit

instance t2Space : T2Space C.G := by
  have (w : C.unitary.W) : T2Space (GeneralLinear n (C.unitary.B w)) :=
    LocalFieldTopology.generalLinear_t2Space (C.unitary.B w) n
  exact C.isClosedEmbedding_toPi.isEmbedding.t2Space

instance secondCountableTopology : SecondCountableTopology C.G := by
  have (w : C.unitary.W) : SecondCountableTopology (GeneralLinear n (C.unitary.B w)) :=
    LocalFieldTopology.generalLinear_secondCountableTopology (C.unitary.B w) n
  exact C.isClosedEmbedding_toPi.isInducing.secondCountableTopology

instance sigmaCompactSpace : SigmaCompactSpace C.G := inferInstance

instance nonarchimedeanGroup : NonarchimedeanGroup C.G :=
  nonarchimedeanGroup_of_totallyDisconnected

instance (P : StandardLeviShape C.unitary) : NonarchimedeanGroup (C.standardLevi P) :=
  nonarchimedeanGroup_of_totallyDisconnected

instance (P : StandardLeviShape C.unitary) : SigmaCompactSpace (C.standardLevi P) := by
  have : SecondCountableTopology C.G := C.secondCountableTopology
  have : SecondCountableTopology (C.standardLevi P) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : LocallyCompactSpace (C.standardLevi P) := inferInstance
  infer_instance

/-- The Levi projection of the principal-series Borel is continuous. -/
theorem continuous_principalSeriesBorel_projection (h2 : IsUnit (2 : S)) :
    Continuous C.principalSeriesBorel.decomposition.projection :=
  (C.principalSeriesMatrixModel h2).continuous_projection C.isClosedEmbedding_toPi.isEmbedding

/-- The upper unipotent radical of the similitude group is a limit of compact subgroups. -/
theorem principalSeriesBorel_isLimitOfCompactSubgroups (h2 : IsUnit (2 : S)) :
    Jacquet.Localization.IsLimitOfCompactSubgroups C.principalSeriesBorel.borel.U :=
  (C.principalSeriesMatrixModel h2).isLimitOfCompactSubgroups C.isClosedEmbedding_toPi

theorem isClosedEmbedding_toPi_comp_standardLevi (P : StandardLeviShape C.unitary) :
    IsClosedEmbedding (C.toPi.comp (C.standardLevi P).subtype) :=
  C.isClosedEmbedding_toPi.comp (C.isClosed_standardLevi P).isClosedEmbedding_subtypeVal

/-- The Levi projection of the Borel of a standard Levi subgroup is continuous. -/
theorem continuous_standardLeviPrincipalSeriesBorel_projection (h2 : IsUnit (2 : S))
    (P : StandardLeviShape C.unitary) :
    Continuous (C.standardLeviPrincipalSeriesBorel P).decomposition.projection :=
  (C.standardLeviMatrixModel h2 P).continuous_projection
    (C.isClosedEmbedding_toPi_comp_standardLevi P).isEmbedding

/-- The upper unipotent radical of a standard Levi subgroup is a limit of compact
subgroups. -/
theorem standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups (h2 : IsUnit (2 : S))
    (P : StandardLeviShape C.unitary) :
    Jacquet.Localization.IsLimitOfCompactSubgroups
      (C.standardLeviPrincipalSeriesBorel P).borel.U :=
  (C.standardLeviMatrixModel h2 P).isLimitOfCompactSubgroups
    (C.isClosedEmbedding_toPi_comp_standardLevi P)

end SimilitudeModel

end Langlands.BaseChange.Unitary
