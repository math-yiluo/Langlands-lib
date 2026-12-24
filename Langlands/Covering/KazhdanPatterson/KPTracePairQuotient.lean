import Langlands.Covering.KazhdanPatterson.KPTracePairBlock
import Langlands.TraceFormula.TwistedOrbitalProduct

/-! # Orbital measures for the two real blocks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open _root_.Topology GeneralLinear BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.Archimedean (unitaryCompact)
open Langlands.Global.RankinSelbergGlobal
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator NNReal ENNReal
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance glBorel (k : ℕ) : MeasurableSpace (GeneralLinear k ℝ) := borel _
private local instance glBorelSpace (k : ℕ) : BorelSpace (GeneralLinear k ℝ) := ⟨rfl⟩
private local instance glSecondCountable (k : ℕ) : SecondCountableTopology (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
private local instance glLocallyCompact (k : ℕ) : LocallyCompactSpace (GeneralLinear k ℝ) :=
  Units.isOpenEmbedding_val.locallyCompactSpace

variable {m : ℕ}
local notation "Q[" x "]" => LeftQuotient (glCentralizer x)

/-- A nonzero regular invariant measure for a real conjugacy class. -/
structure RealOrbitMeasure (x : GeneralLinear m ℝ) where
  μ : Measure Q[x]
  regular : μ.Regular
  nonzero : μ ≠ 0
  invariant : ∀ g, MeasurePreserving (rightTranslate (glCentralizer x) g) μ μ

attribute [instance] RealOrbitMeasure.regular

theorem realOrbitQuotient_t2 (x : GeneralLinear m ℝ) : T2Space Q[x] :=
  leftQuotient_t2Space _ (isClosed_twistedCentralizer_id x)

theorem realOrbitQuotient_countable (x : GeneralLinear m ℝ) : SecondCountableTopology Q[x] :=
  (leftQuotient_isOpenQuotientMap (glCentralizer x)).secondCountableTopology

theorem realOrbitQuotient_locallyCompact (x : GeneralLinear m ℝ) : LocallyCompactSpace Q[x] :=
  leftQuotient_locallyCompactSpace _

attribute [local instance] realOrbitQuotient_t2 realOrbitQuotient_countable
  realOrbitQuotient_locallyCompact

theorem RealOrbitMeasure.nonempty {x : GeneralLinear m ℝ} (hx : IsRegularSemisimple x) :
    Nonempty (RealOrbitMeasure x) := by
  let H := glCentralizer x
  have hH : IsClosed (H : Set (GeneralLinear m ℝ)) := isClosed_twistedCentralizer_id x
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  let μ : Measure (GeneralLinear m ℝ) := Measure.haar
  let η : Measure H := Measure.haar
  have : μ.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  have : η.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  have : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant ℝ m μ
  have : η.IsMulRightInvariant := ⟨fun z => by
    have he : (· * z) = (z * ·) := funext fun w => Subtype.ext
      (commute_of_mem_glCentralizer_of_isRegularSemisimple hx w.property z.property).eq
    rw [he,map_mul_left_eq_self]⟩
  obtain ⟨ν,hν⟩ := compatibleMeasureExists H hH μ η
  exact ⟨ν,hν.regular,hν.nonzero,hν.right_invariant⟩

variable {k : ℕ} [NeZero k]
local notation "M" => (realPairShape k).Levi ℝ
local notation "Y" => GeneralLinear k ℝ
local notation "V" => GeneralLinear 2 ℝ
local notation "A[" y "," v "]" => twistedCentralizer (MonoidHom.id M) (realPairLevi k (y,v))

/-- Combining the two block orbits into a single Levi orbit. -/
def realPairQuotient (y : Y) (v : V) : Q[y] × Q[v] ≃ₜ LeftQuotient A[y,v] :=
  twistedOrbitProductHomeomorph (realPairLevi k) (MonoidHom.id Y) (MonoidHom.id V)
    (MonoidHom.id M) (fun _ => rfl) (realPairLevi k (y,v))

theorem realPairQuotient_mk (y : Y) (v : V) (a : Y) (b : V) :
    realPairQuotient y v (leftQuotientMap (glCentralizer y) a, leftQuotientMap (glCentralizer v) b) =
      leftQuotientMap A[y,v] (realPairLevi k (a,b)) :=
  twistedOrbitProductHomeomorph_mk (realPairLevi k) (MonoidHom.id Y) (MonoidHom.id V)
    (MonoidHom.id M) (fun _ => rfl) (realPairLevi k (y,v)) (a,b)

variable {y : GeneralLinear k ℝ} {v : GeneralLinear 2 ℝ}

/-- Product of the orbital measures transported to the Levi quotient. -/
def realPairMeasure (μ : RealOrbitMeasure y) (ν : RealOrbitMeasure v) :
    Measure (LeftQuotient A[y,v]) := (μ.μ.prod ν.μ).map (realPairQuotient y v)

theorem realPairMeasure_regular (μ : RealOrbitMeasure y) (ν : RealOrbitMeasure v) :
    (realPairMeasure μ ν).Regular := by
  have : (μ.μ.prod ν.μ).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact Measure.Regular.map (realPairQuotient y v)

theorem realPairMeasure_ne_zero (μ : RealOrbitMeasure y) (ν : RealOrbitMeasure v) :
    realPairMeasure μ ν ≠ 0 := by
  apply (Measure.map_ne_zero_iff (realPairQuotient y v).measurable.aemeasurable).mpr
  rw [Ne, ← Measure.measure_univ_eq_zero, ← Set.univ_prod_univ, Measure.prod_prod]
  exact mul_ne_zero (mt Measure.measure_univ_eq_zero.mp μ.nonzero)
    (mt Measure.measure_univ_eq_zero.mp ν.nonzero)

theorem realPairMeasure_invariant (μ : RealOrbitMeasure y) (ν : RealOrbitMeasure v) (g : M) :
    MeasurePreserving (rightTranslate A[y,v] g) (realPairMeasure μ ν) (realPairMeasure μ ν) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (realPairLevi k).surjective g
  let e := realPairQuotient y v
  have he : rightTranslate A[y,v] (realPairLevi k (a,b)) ∘ e =
      e ∘ Prod.map (rightTranslate (glCentralizer y) a) (rightTranslate (glCentralizer v) b) := by
    funext ⟨q,r⟩
    induction q using Quotient.inductionOn with
    | h z =>
      induction r using Quotient.inductionOn with
      | h w =>
        change rightTranslate A[y,v] (realPairLevi k (a,b))
          (realPairQuotient y v (leftQuotientMap _ z, leftQuotientMap _ w)) =
          realPairQuotient y v (leftQuotientMap _ (z * a), leftQuotientMap _ (w * b))
        rw [realPairQuotient_mk, realPairQuotient_mk, ← Prod.mk_mul_mk, map_mul]
        rfl
  have hp := (μ.invariant a).prod (ν.invariant b)
  refine ⟨(rightTranslate _ _).measurable, ?_⟩
  unfold realPairMeasure
  rw [Measure.map_map (rightTranslate _ _).measurable e.measurable, he,
    ← Measure.map_map e.measurable hp.measurable, hp.map_eq]

end Langlands.KazhdanPatterson
