import Langlands.BaseChange.Unitary.SimilitudeCyclicGrading
import Langlands.BaseChange.Unitary.SimilitudeNormDensity
import Langlands.BaseChange.Unitary.SimilitudeTwistedRegularLevel
import Langlands.BaseChange.Unitary.SimilitudeJacquet

/-! # Twisted spherical separation from ordinary spherical separation -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel
variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

attribute [local instance high] borelMeasurableSpace
attribute [local instance] borelSpace

private local instance modelTotallyDisconnected : TotallyDisconnectedSpace C.G := by
  let (w : C.unitary.W) : TotallyDisconnectedSpace (C.unitary.B w) :=
    letI := (C.unitary.localData w).valuativeRel
    letI := (C.unitary.localData w).localField
    LocalFieldTopology.totallyDisconnectedSpace _
  let : TotallyDisconnectedSpace C.unitary.R :=
    inferInstanceAs (TotallyDisconnectedSpace
      (∀ w : C.unitary.W, Fin n → Fin n → C.unitary.B w))
  let : TotallyDisconnectedSpace C.H :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn
      Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  exact ⟨isTotallyDisconnected_of_image C.continuous_matrixUnit.continuousOn
    C.matrixUnit_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

private local instance leviBorelMeasurableSpace (P : StandardLeviShape C.unitary) :
    MeasurableSpace (C.standardLevi P) :=
  _root_.borel _

private local instance leviBorelSpace (P : StandardLeviShape C.unitary) :
    BorelSpace (C.standardLevi P) :=
  ⟨rfl⟩

end SimilitudeModel

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace SimilitudeModel.modelTotallyDisconnected
  SimilitudeModel.leviBorelMeasurableSpace SimilitudeModel.leviBorelSpace

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

namespace UnramifiedSimilitudeDatum

variable {r : ℕ} (D : UnramifiedSimilitudeDatum F (r + 1))
  (P : StandardLeviShape D.base.unitary) (Q : StandardLeviShape D.upper.unitary)

/-- Twisted separation for a pair of standard Levi subgroups related by scalar extension,
for all compatible choices of root coordinates. -/
def ExtendedLeviTwistedSeparation (hQ : Q = D.extendStandardLeviShape P) : Prop :=
  let q := (LocalFieldData.ofInstances F).residueCardinality
  D.base.ForMatrixRootData (D.base.standardLeviPrincipalSeriesBorel P)
    (D.base.standardLeviTorusInclusion P) (some P) q (fun _ R₀ =>
      D.upper.ForMatrixRootData (D.upper.standardLeviPrincipalSeriesBorel Q)
        (D.upper.standardLeviTorusInclusion Q) (some Q) q
        (fun _ R => (D.leviNormComparison P Q hQ).TwistedSphericalSeparation R R₀))

theorem extendedLeviTwistedSeparation_of (hQ : Q = D.extendStandardLeviShape P)
    (h2 : IsUnit (2 : D.extension.L)) (hw : UnramifiedSimilitudeElementaryTraceWeights D)
    (hs : UnramifiedSimilitudeSphericalWeightSeparation D) :
    D.ExtendedLeviTwistedSeparation P Q hQ := by
  refine ⟨(hw.1.2 P).1, fun T₀ R₀ _ hR₀ => ⟨(hw.2.2 Q).1, fun T R hq hR => ?_⟩⟩
  exact (D.leviNormComparison P Q hQ).twistedSphericalSeparation_of_grading R R₀
    (D.upper.standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups h2 Q)
    (D.upper.standardLeviPrincipalSeriesBorel_isIwasawa h2 Q).exists_mul_mem
    (fun a ha b hb => Subtype.ext (D.upper.torus_commute ⟨a, ha⟩ ⟨b, hb⟩).eq)
    (D.continuous_leviCyclicBorelActionOf P Q hQ)
    (D.exists_twistedElementaryTraceLevel_standardLevi P Q hQ hR hR₀)
    (D.standardLevi_elementaryTraceDensity_mul_halfModulus_norm P Q hQ R₀ hR₀)
    (D.upper.standardLeviPrincipalSeriesBorel_jacquetStatement h2 Q)
    ((hw.2.2 Q).2 T R hq hR) ((hs.2.2 Q).2 T R hq hR) (D.levi_hasCanonicalGrading P Q hQ h2)

end UnramifiedSimilitudeDatum

/-- Ordinary elementary weights and spherical separation imply Labesse's twisted separation. -/
theorem unramifiedSimilitudeTwistedSphericalSeparation_of {n : ℕ} [NeZero n]
    (D : UnramifiedSimilitudeDatum F n) (hw : UnramifiedSimilitudeElementaryTraceWeights D)
    (hs : UnramifiedSimilitudeSphericalWeightSeparation D) :
    UnramifiedSimilitudeTwistedSphericalSeparation D := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    have h2 : IsUnit (2 : D.extension.L) := by
      simpa only [map_ofNat] using (IsUnit.mk0 (2 : F) two_ne_zero).map (algebraMap F D.extension.L)
    constructor
    · refine ⟨D.cyclicBorelAction, D.normComparison, rfl, rfl, rfl, hw.1.1.1,
        fun T₀ R₀ _ hR₀ => ⟨hw.2.1.1, fun T R hq hR => ?_⟩⟩
      exact D.normComparison.twistedSphericalSeparation_of_grading R R₀
        (D.upper.principalSeriesBorel_isLimitOfCompactSubgroups h2)
        (D.upper.principalSeriesBorel_isIwasawa h2).exists_mul_mem
        (fun a ha b hb => (D.upper.torus_commute ⟨a, ha⟩ ⟨b, hb⟩).eq)
        D.continuous_action (D.exists_twistedElementaryTraceLevel hR hR₀)
        (D.elementaryTraceDensity_mul_halfModulus_norm R₀ hR₀)
        (D.upper.principalSeriesBorel_jacquetStatement h2)
        (hw.2.1.2 T R hq hR) (hs.2.1.2 T R hq hR) (D.hasCanonicalGrading h2)
    · intro P
      exact ⟨D.leviCyclicBorelActionOf P _ rfl, D.leviNormComparison P _ rfl, rfl, rfl,
        fun _ => rfl, D.extendedLeviTwistedSeparation_of P _ rfl h2 hw hs⟩

end Langlands.BaseChange.Unitary
