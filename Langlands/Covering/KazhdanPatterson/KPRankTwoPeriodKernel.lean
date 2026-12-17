import Langlands.Covering.KazhdanPatterson.KPRankTwoPeriodWeil
import Langlands.Covering.KazhdanPatterson.KPTraceSplitMeasures
import Langlands.TraceFormula.TwistedKernelOperator

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported NNReal

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
  GeneralLinearGroupPoints Langlands.QuotientIntegration JacquetLanglands

variable {F : Type} [Field F] [NumberField F] {r : ℕ}
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (r+1))
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (r+1)) _
local notation "H" => AdelicGroupPoints F G
local notation "N" => AdelicGL.determinantNormOne F (r+1)
local notation "Δ" => adelicDeterminantNormOneRational F (r+1)
local notation "p" => normOneAdelicHomeomorph F (r+1)
local notation "E" => kpTraceLinearQuotientHomeomorph F r
local notation "ν" => Measure.map E (normOneRationalQuotientHaarMeasure F G)
local notation "δ₀" => Measure.map p (Measure.haar : Measure (normOneSubgroup F G))
local notation "hn" => Nat.succ_ne_zero r
local notation "j" => periodQuotientHomeomorph F r
private local instance : MeasurableSpace (LeftQuotient Δ) := borel _
private local instance : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : T2Space (N) := (p).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F (r+1)
local notation "Y" => CanonicalQuotient F G
local notation "θ" => MonoidHom.id (↥N)
local notation "hθ" => (fun _ h => h)

variable (F r) in
/-- The quotient measure on rational classes of determinant-norm-one matrices
obtained by transporting the norm-one quotient Haar measure. -/
def ordinaryPeriodMeasure : Measure (LeftQuotient Δ) := ν

theorem periodQuotientHomeomorph_preserving :
    MeasurePreserving j (ordinaryPeriodMeasure F r) (canonicalMeasure F G) :=
  kpTraceLinearQuotientHomeomorph.preserving

variable [MeasurableSpace (AdelicGL.determinantNormOne F (r+1))]
  [BorelSpace (AdelicGL.determinantNormOne F (r+1))]

theorem ordinaryPeriodMeasure_compatible :
    IsCompatible Δ δ₀ Measure.count (ordinaryPeriodMeasure F r) :=
  kpTraceLinearQuotientHomeomorph.compatible

variable [LocallyCompactSpace (AdelicGL.determinantNormOne F (r+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne F (r+1))]
  (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]

/-- The normalized canonical period on the norm-one quotient equals the
untwisted geometric kernel diagonal. -/
theorem ordinaryPeriod_kernel [(δ₀).IsHaarMeasure] (f : C_c(H, ℂ)) (q : LeftQuotient Δ) :
    kpTraceLinearSplitScale F r α 1 * canonicalPeriod hGL f (j q) =
      twistedKernelDiagonal Δ θ hθ (ordinarySplitAverage α hn f) q := by
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  rw [periodQuotientHomeomorph_mk, canonicalPeriod_ordinarySplitAverage α hn,
    ← mul_assoc, mul_comm (kpTraceLinearSplitScale F r α 1), periodHaarFactor_mul_splitScale,
    one_mul, twistedKernelDiagonal_mk, twistedKernel]
  let a := ordinarySplitAverage α hn f
  let : SecondCountableTopology (Δ) := TopologicalSpace.Subtype.secondCountableTopology (Δ : Set N)
  let : Countable (Δ) := TopologicalSpace.separableSpace_iff_countable.mp
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  let : MeasurableSingletonClass (Δ) := ⟨fun x => (isOpen_discrete {x}).measurableSet⟩
  have hs := hasFiniteSupport_twistedKernel_terms Δ θ continuous_id a y y
  have hi : Integrable (fun g : Δ => a (y⁻¹ * g.val * y)) Measure.count :=
    integrable_count_iff.mpr (summable_of_hasFiniteSupport hs).norm
  simp only [← mul_assoc, MonoidHom.id_apply]
  rw [integral_countable hi]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, a]

/-- Changing the quotient in the cutoff integral introduces no further scalar. -/
theorem ordinaryPeriod_cutoff [(δ₀).IsHaarMeasure] (f : C_c(H, ℂ)) (C : Set Y) :
    kpTraceLinearSplitScale F r α 1 * (∫ x in C, canonicalPeriod hGL f x ∂canonicalMeasure F G) =
      ∫ q in (j) ⁻¹' C, twistedKernelDiagonal Δ θ hθ (ordinarySplitAverage α hn f) q
        ∂ordinaryPeriodMeasure F r := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hGL
  have hp := periodQuotientHomeomorph_preserving (F := F) (r := r)
  rw [← hp.setIntegral_preimage_emb (j).toMeasurableEquiv.measurableEmbedding,
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (ordinaryPeriod_kernel α f))

end Langlands.KazhdanPatterson.RankTwoMoments
