import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixModulus
import Langlands.BaseChange.Unitary.SimilitudeTraceWeightsReduction
import Langlands.BaseChange.Unitary.SimilitudeRootDataLevels
import Langlands.BaseChange.Unitary.PrincipalSeriesAdmissibility
import Langlands.BaseChange.Unitary.SimilitudeElementaryDensity
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.BaseChange.Unitary.SimilitudeIwasawa
import Langlands.BaseChange.Unitary.SimilitudeLeviIwasawa
import Langlands.BaseChange.Unitary.SimilitudeJacquet
import Langlands.Representation.Jacquet.ElementaryTraceProof

/-! # Elementary trace weights of unramified similitude groups from root coordinates

See `SimilitudeElementaryTraceWeightsAssembly.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {r : ℕ} (C : SimilitudeModel S (r + 1))

attribute [local instance high] borelMeasurableSpace
attribute [local instance] borelSpace
private local instance levelHaar_isHaarMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    (B : PrincipalSeries.BorelData G) : B.levelHaar.IsHaarMeasure := by
  unfold PrincipalSeries.BorelData.levelHaar PrincipalSeries.BorelData.compactOpenHaar
  infer_instance

private local instance totallyDisconnectedSpace_G : TotallyDisconnectedSpace C.G := by
  let (w : C.unitary.W) : TotallyDisconnectedSpace (C.unitary.B w) :=
    letI := (C.unitary.localData w).valuativeRel
    letI := (C.unitary.localData w).localField
    LocalFieldTopology.totallyDisconnectedSpace _
  let : TotallyDisconnectedSpace C.unitary.R :=
    inferInstanceAs (TotallyDisconnectedSpace
      (∀ w : C.unitary.W, Fin (r + 1) → Fin (r + 1) → C.unitary.B w))
  let : TotallyDisconnectedSpace C.H :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn
      Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  exact ⟨isTotallyDisconnected_of_image C.continuous_matrixUnit.continuousOn
    C.matrixUnit_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

private local instance leviMeasurableSpace (P : StandardLeviShape C.unitary) :
    MeasurableSpace (C.standardLevi P) :=
  _root_.borel _

private local instance leviBorelSpace (P : StandardLeviShape C.unitary) :
    BorelSpace (C.standardLevi P) :=
  ⟨rfl⟩

/-- Labesse's elementary trace weights in the similitude group, for root coordinates of matrix
type. -/
theorem principalSeriesBorel_elementaryTraceWeights (h2 : IsUnit (2 : S))
    {T : PrincipalSeries.TorusCoordinates C.principalSeriesBorel}
    (R : PrincipalSeries.RootData T) (hR : C.HasMatrixRootData T R (MonoidHom.id C.T) none) :
    PrincipalSeries.ElementaryTraceWeights R := by
  have := C.compactSpace_leftQuotient_B
  exact C.principalSeriesBorel.elementaryTraceWeights_of R
    (fun a ha b hb => (C.torus_commute ⟨a, ha⟩ ⟨b, hb⟩).eq)
    (C.principalSeriesBorel_jacquetStatement h2)
    (C.principalSeriesBorel_isLimitOfCompactSubgroups h2)
    (fun χ V hV => C.principalSeriesBorel.isAdmissible_of_isSubquotient
      ((C.continuous_principalSeriesBorel_projection h2).congr (fun _ =>
        PrincipalSeries.BorelData.decomposition_projection_eq _ _)) χ V hV)
    (C.exists_elementaryTraceLevel (T := T) (R := R) hR)
    (fun V hV J Nbar t => Jacquet.elementaryTraceStatement _ V.representation hV _ J _ _ Nbar _ _ _ t)
    (fun t _ => C.elementaryTraceDensity_mul_halfModulus R hR t)

/-- Labesse's elementary trace weights in a standard Levi subgroup, for root coordinates of
matrix type. -/
theorem standardLeviPrincipalSeriesBorel_elementaryTraceWeights (h2 : IsUnit (2 : S))
    (P : StandardLeviShape C.unitary)
    {T : PrincipalSeries.TorusCoordinates (C.standardLeviPrincipalSeriesBorel P)}
    (R : PrincipalSeries.RootData T)
    (hR : C.HasMatrixRootData T R (C.standardLeviTorusInclusion P) (some P)) :
    PrincipalSeries.ElementaryTraceWeights R := by
  have := C.compactSpace_leftQuotient_standardLevi P
  exact (C.standardLeviPrincipalSeriesBorel P).elementaryTraceWeights_of R
    (fun a ha b hb => Subtype.ext (C.torus_commute ⟨a, ha⟩ ⟨b, hb⟩).eq)
    (C.standardLeviPrincipalSeriesBorel_jacquetStatement h2 P)
    (C.standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups h2 P)
    (fun χ V hV => (C.standardLeviPrincipalSeriesBorel P).isAdmissible_of_isSubquotient
      ((C.continuous_standardLeviPrincipalSeriesBorel_projection h2 P).congr (fun _ =>
        PrincipalSeries.BorelData.decomposition_projection_eq _ _)) χ V hV)
    (C.exists_elementaryTraceLevel_standardLevi P (T := T) (R := R) hR)
    (fun V hV J Nbar t => Jacquet.elementaryTraceStatement _ V.representation hV _ J _ _ Nbar _ _ _ t)
    (fun t _ => C.standardLevi_elementaryTraceDensity_mul_halfModulus h2 P R hR t)

/-- The elementary trace weights of a similitude model, given root coordinates of matrix type
in the group and in its standard Levi subgroups. -/
theorem elementaryTraceWeights_of_exists (h2 : IsUnit (2 : S)) (q : ℕ)
    (hex : ∃ (T : PrincipalSeries.TorusCoordinates C.principalSeriesBorel) (R : PrincipalSeries.RootData T), T.q = q ∧ C.HasMatrixRootData T R (MonoidHom.id C.T) none)
    (hexP : ∀ P : StandardLeviShape C.unitary,
      ∃ (T : PrincipalSeries.TorusCoordinates (C.standardLeviPrincipalSeriesBorel P)) (R : PrincipalSeries.RootData T), T.q = q ∧
      C.HasMatrixRootData T R (C.standardLeviTorusInclusion P) (some P)) :
    C.ElementaryTraceWeights q :=
  ⟨⟨hex, fun _ R _ hR => C.principalSeriesBorel_elementaryTraceWeights h2 R hR⟩,
    fun P => ⟨hexP P, fun _ R _ hR => C.standardLeviPrincipalSeriesBorel_elementaryTraceWeights
      h2 P R hR⟩⟩

end SimilitudeModel

end Langlands.BaseChange.Unitary
