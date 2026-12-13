import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussContinuationReduction
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussOpenCell
import Langlands.Covering.KazhdanPatterson.KPComplexKFiniteJacquetNonzero
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerCharacterScaling

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField KTheory _root_.MeasureTheory
open Langlands.Global (Adeles)
open Langlands.Covering.GenuineAutomorphic
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)

local notation "D" => C.datum
local notation "P" => Fin 2 → ℂ
local notation "δ[" p "]" => kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex p)
  (C.gaussComplexAdelicPlaceLift p) (C.gaussComplexAdelicPlaceLift_projection p)
open Langlands.Global (AdeleQuotient FinitePlace)
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open KPRankTwoGaussExpansion

variable {ψ : AddChar (Adeles K) Circle} {S : Finset (Langlands.Global.FinitePlace K)}

set_option maxHeartbeats 900000 in
/-- At each complex place choose a compact-finite flat family with continued
Jacquet value nonzero at the original inducing parameter. -/
theorem nonempty_gaussContinuedFamilies (ω : kpPowerCenterPreimage D 0 →* ℂˣ)
    (hω : letI := C.localTopology; letI := (D).adelicTopology; Continuous ω)
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (x : Kˣ) :
    Nonempty (C.GaussContinuedFamilies ω ψ x) := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let _ := (D).adelicTopology
  have hdiag (p : InfinitePlace K) : ∃ (k : Fin 2 → ℤ) (e : P),
      ∀ d : Fin 2 → ℂˣ, (ω (δ[p] d) : ℂ) = ∏ i, kpComplexCharacter (k i) (e i) (d i) := by
    have hs : Continuous (C.gaussComplexAdelicPlaceLift p) :=
      ((D).continuous_localEmbedding C.isOpen_liftedLevel (.inr p)).comp
        (C.isKPComplexPlaceSplitting_gaussComplexSplitting p).1
    obtain ⟨k, e, hd, _⟩ :=
      kpComplexPlaceFlatRestriction D 0 (IsTotallyComplex.isComplex p) C.gaussUnipotentFamily ω
        coefficient_pow hω (C.gaussComplexAdelicPlaceLift p) (C.gaussComplexAdelicPlaceLift_projection p) hs
    exact ⟨k, e, hd⟩
  choose k e hd using hdiag
  choose a ha using fun p => exists_gaussAdelicComplexPhase_eq hψ p (gaussComplexRationalUnit p x)
  let μ : AdditiveHaarMeasure ℂ := ⟨volume, inferInstance, inferInstance⟩
  choose F J hF hJ heq hne hFne using fun p =>
    exists_kpComplexKFiniteFlatFamily_openCellIntegral_ne_zero (r := 1) μ (a p) (k p) (e p)
  refine ⟨⟨k, e, F, hd, fun p => (hF p).1, fun p => ((hF p).2 (e p)).2, hFne,
    J, hJ, hne, ?_⟩⟩
  intro p t ht
  rw [ha p, heq p t ht]
  exact (gaussJacquetIntegral_eq_openCellIntegral μ (a p) (F p t)).symm

omit [IsTotallyComplex K] in
/-- The diagonal shift follows from rational invariance and the central kernel
of exponent dividing the degree of the cover. -/
theorem gaussWhittakerScaling [CompactSpace (AdeleQuotient K)]
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (x : Kˣ) : C.GaussWhittakerScaling ψ x := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let _ := (D).adelicTopology
  let _ := (D).adelic_isTopologicalGroup C.isOpen_liftedLevel
  intro g hg
  simpa only [mul_one, gaussScaledCharacter] using
    borelWhittakerCoefficient_rankTwo_scale C.gaussUnipotentFamily
      (kpNumberFieldAdelicProjection_ker_commute D) (Nat.pos_of_ne_zero (NeZero.ne n))
      (kpNumberFieldAdelicProjection_ker_pow D coefficient_pow) (φ := g) hg ψ hψ.2.1 x 1

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
