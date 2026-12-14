import Langlands.Covering.KazhdanPatterson.KPLinearTraceWeight
import Langlands.Covering.KazhdanPatterson.KPRankTwoSatakeMoments
import Langlands.Covering.KazhdanPatterson.KPIsobaricBlockProduct
import Langlands.Representation.Unramified.SphericalHeckeSpectrumExistenceProof
import Langlands.TraceFormula.DivisionAlgebraSimpleTraceComparisonStatement
import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationReduction

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

namespace RankTwoMoments

variable {K : Type} [Field K] [NumberField K]

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin 2)
local notation "H" => CanonicalL2 K 1

/-- The normalized trace and determinant monomial in the mass-one spherical corner. -/
def ordinaryTest {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) (m : ℕ) (k : ℤ) :
    SphericalHeckeAlgebra F 1 :=
  U F ^ m * ↑((standardHeckeElement_last_isUnit F 1).unit ^ k)

private theorem continuous_local (v : FinitePlace K) (x : H) :
    Continuous fun g => canonicalL2BoundedRightAction hGL (kpLinearPlaceMap K 1 v g) x :=
  (continuous_canonicalL2RightAction_orbit hGL x).comp
    ((continuous_ofPlace K _ (.inr v)).comp (localGLHomeomorph K 2 (.inr v)).symm.continuous)

attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology

theorem continuous_ordinaryAction (v : FinitePlace K) (x : H) :
    Continuous fun g => canonicalL2BoundedRightAction hGL (kpLinearPlaceMap K 1 v g) x := by
  let C := fun τ : TopologicalSpace (FiniteLocalGL K 2 v) =>
    @Continuous _ _ τ _ (fun g => canonicalL2BoundedRightAction hGL (kpLinearPlaceMap K 1 v g) x)
  exact (congrArg C (FiniteAdelicGL.localGL_topology_eq K v 2)).mp (continuous_local v x)

variable (V : Finset (FinitePlace K))
local notation "W" => {v // v ∉ V}

/-- Apply an outside spherical test by integration in the full ordinary quotient. -/
def ordinaryHecke (w : W) (f : SphericalHeckeAlgebra (padicField w.val) 1) : H →L[ℂ] H :=
  kpLinearHilbertHecke (canonicalL2BoundedRightAction hGL) (norm_canonicalL2RightAction hGL)
    (fun u : W => kpLinearPlaceMap K 1 u.val) (fun u => continuous_ordinaryAction u.val) w f

/-- The product is in list order and permits repeated places. -/
def ordinaryWordOperator (l : List (W × ℕ × ℤ)) : H →L[ℂ] H :=
  (l.map fun a : W × ℕ × ℤ => ordinaryHecke (K := K) V a.1
    (ordinaryTest (p := residuePrime a.1.val) (padicField a.1.val) a.2.1 a.2.2)).prod

/-- Compression of a bounded operator to the full ordinary discrete spectrum. -/
def ordinaryDiscrete (B : H →L[ℂ] H) :
    discreteSpectrum K GLG hGL →L[ℂ] discreteSpectrum K GLG hGL :=
  (discreteSpectrum K GLG hGL).orthogonalProjectionOnto ∘L B ∘L
    (discreteSpectrum K GLG hGL).subtypeL

end RankTwoMoments

open RankTwoMoments

/-- The full ordinary discrete expansion for the outside mixed moments. -/
def KPRankTwoOrdinaryMomentsStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (S : CuspidalOperatorRealization K 1) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (t : SpectralSystem (FinitePlace K) 2),
    CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass t →
  letI : CompleteSpace (cuspidalRealizationClosure K 1 S) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  ∀ V : Finset (FinitePlace K), t.exceptional ⊆ V →
  let W := {v // v ∉ V}
  ∃ (J : Type) (z : J → W → Pair) (y : W → Pair) (R : W → ℝ),
    (∀ j w, Hermitian (z j w) ∧ ‖RankTwoMoments.trace (z j w)‖ ≤ R w) ∧
    (∀ w : W, ∀ ht : w.val ∉ t.exceptional, Eigenvalues.ofTuple (y w) = t.eigenvalues w.val ht) ∧
    (∀ j, ∃ (m : ℕ) (a : Fin m → PositiveRankCuspidalClass K),
      Finset.univ.val.map a ≠ IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass) ∧
      KPIsobaricBlockProduct (V := V) a (fun w => Eigenvalues.ofTuple (z j w))) ∧
    ∀ B : CanonicalL2 K 1 →L[ℂ] CanonicalL2 K 1,
      (∀ v ∉ V, ∀ x, ∀ g ∈ sphericalSubgroup (padicField v) 1,
        canonicalL2LocalAction K 1 v g (B x) = B x) →
      IsTraceClass (ordinaryDiscrete (K := K) B) →
      ∃ c : J → ℂ, Summable c ∧ ∀ l : List (W × ℕ × ℤ),
        Summable (fun j => word l (z j) * c j) ∧
        operatorTrace (ordinaryDiscrete (K := K) (ordinaryWordOperator (K := K) V l * B)) =
          word l y * operatorTrace (kpLinearCompression K 1 B ⟨S, hS⟩) +
          ∑' j, word l (z j) * c j

end Langlands.KazhdanPatterson
