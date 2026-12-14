import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrbitTensor
import Langlands.Covering.KazhdanPatterson.KPFixedCentreCompactAverage
import Langlands.BaseChange.OrbitalMeasureExistence

/-! # Simultaneous factorization at a rational regular semisimple root -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.KazhdanPatterson

open Global TraceFormula BaseChange JacquetLanglands KTheory NumberField IsDedekindDomain
open MeasureTheory QuotientIntegration Filter
open scoped Classical
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ} (hr : r ≠ 0)
  (δ : AdelicGL.determinantNormOne K r)
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun v : V => GeneralLinear r (KTheory.placeCompletion K v)
local notation "G" => AdelicGL.determinantNormOne K r
local notation "W" => fun v : V => GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings v)
local notation "E" => kpAdelicGLEval r
local notation "N" => kpOrbitNormalize (K := K) hr
local notation "A" => twistedCentralizer (MonoidHom.id G) δ
local notation "H" => fun v : V => glCentralizer (kpOrbitEval (K := K) (r := r) v δ)
open private exists_compatible_of_closed isClosed_glCentralizer from Langlands.BaseChange.OrbitalMeasureExistence
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion

private theorem localGLTopology (v : V) :
    T2Space (L v) ∧ LocallyCompactSpace (L v) ∧ SecondCountableTopology (L v) := by
  have h : T2Space (KTheory.placeCompletion K v) ∧ LocallyCompactSpace (KTheory.placeCompletion K v) ∧
      SecondCountableTopology (KTheory.placeCompletion K v) := by
    cases v with
    | inl v =>
      let F := (HeightOneSpectrum.adicAbv K v).Completion
      exact ⟨inferInstanceAs (T2Space F), inferInstanceAs (LocallyCompactSpace F),
        LocalFieldTopology.secondCountableTopology F⟩
    | inr w =>
      refine ⟨inferInstanceAs (T2Space w.Completion), inferInstanceAs (LocallyCompactSpace w.Completion), ?_⟩
      by_cases hw : w.IsReal
      · exact (isometryEquivRealOfIsReal hw).toHomeomorph.secondCountableTopology
      · exact (isometryEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)).toHomeomorph.secondCountableTopology
  obtain ⟨h₁, h₂, h₃⟩ := h
  let F := KTheory.placeCompletion K v
  have : LocallyCompactSpace (Matrix (Fin r) (Fin r) F) := inferInstanceAs (LocallyCompactSpace (Fin r → Fin r → F))
  have : SecondCountableTopology (Matrix (Fin r) (Fin r) F) := inferInstanceAs (SecondCountableTopology (Fin r → Fin r → F))
  have : SecondCountableTopology (Matrix (Fin r) (Fin r) F)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact ⟨inferInstance, inferInstance, Units.isInducing_embedProduct.secondCountableTopology⟩

/-- Invariant regular local quotient measures on the family of centralizer quotients. -/
def IsKPOrbitMeasureFamily (ν : ∀ v : V, Measure (LeftQuotient (H v))) : Prop :=
  ∀ v, (ν v).Regular ∧ ∀ g, MeasurePreserving (rightTranslate (H v) g) (ν v) (ν v)

/-- The measures may be chosen before either integrand and the global orbital measure. -/
theorem exists_kpOrbitPair [LocallyCompactSpace G] [T2Space G]
    (hδ : ∀ v, IsRegularSemisimple (kpOrbitEval (K := K) (r := r) v δ)) :
    ∃ ν : ∀ v : V, Measure (LeftQuotient (H v)), IsKPOrbitMeasureFamily δ ν ∧
      ∀ (u w : LeftQuotient A → ℂ) (F D : ∀ v : V, LeftQuotient (H v) → ℂ),
      HasKPOrbitTensor hr δ u F → HasKPOrbitTensor hr δ w D →
      ∀ (μ : Measure (LeftQuotient A)) [IsFiniteMeasureOnCompacts μ],
      (∀ g, MeasurePreserving (rightTranslate A g) μ μ) →
      ∀ᶠ S : Finset V in atTop, ∃ m : ℂ,
        (∫ q, u q ∂μ) = m * (∏ v ∈ S, ∫ z, F v z ∂ν v) ∧
        (∫ q, w q ∂μ) = m * (∏ v ∈ S, ∫ z, D v z ∂ν v) := by
  have : ∀ v : V, T2Space (L v) := fun v => (localGLTopology (r := r) v).1
  have : ∀ v : V, LocallyCompactSpace (L v) := fun v => (localGLTopology (r := r) v).2.1
  have : ∀ v : V, SecondCountableTopology (L v) := fun v => (localGLTopology (r := r) v).2.2
  let : ∀ v : V, MeasurableSpace (L v) := fun v => borel _
  have : ∀ v : V, BorelSpace (L v) := fun v => ⟨rfl⟩
  have hc (v : V) : IsClosed (H v : Set (L v)) := isClosed_glCentralizer _
  have : ∀ v : V, LocallyCompactSpace (H v) := fun v => (hc v).locallyCompactSpace
  let dL : ∀ v : V, Measure (L v) := fun v => Measure.haar
  let dH : ∀ v : V, Measure (H v) := fun v => Measure.haar
  have : ∀ v, (dL v).IsHaarMeasure := fun _ => inferInstanceAs (Measure.IsHaarMeasure Measure.haar)
  have : ∀ v, (dH v).IsHaarMeasure := fun _ => inferInstanceAs (Measure.IsHaarMeasure Measure.haar)
  have : ∀ v, (dL v).IsMulRightInvariant := fun v => generalLinear_haar_rightInvariant _ r (dL v)
  have : ∀ v, (dH v).IsMulRightInvariant := by
    intro v
    refine ⟨fun t => ?_⟩
    have heq : (· * t) = (t * ·) := funext fun s => glCentralizer_mul_comm (hδ v) s t
    rw [heq, map_mul_left_eq_self]
  choose ν hν using fun v => exists_compatible_of_closed (H v) (hc v) (dL v) (dH v)
  refine ⟨ν, fun v => ⟨(hν v).regular, (hν v).right_invariant⟩, ?_⟩
  intro u w F D hu hw μ _ hμ
  exact hu.pair hw μ hμ dL dH ν hν

local notation "R" => kpTraceNormOneEmbedding K r
local notation "B" => fun (x : RationalGL K r) (v : V) => baseChange K (KTheory.placeCompletion K v) r x
set_option quotPrecheck false in
local notation "T" => fun (y : ∀ v : V, L v) (v : V) => glCentralizer (y v)
local notation "Z" => fun (x : RationalGL K r) => twistedCentralizer (MonoidHom.id G) (R x)

/-- The product condition in local coordinates given by scalar extension. -/
def HasKPRationalTensor (x : RationalGL K r) (u : LeftQuotient (Z x) → ℂ)
    (y : ∀ v : V, L v) (F : ∀ v : V, LeftQuotient (T y v) → ℂ) : Prop :=
  HasCompactSupport u ∧ (∀ v, Measurable (F v)) ∧ ∀ᶠ S : Finset V in atTop,
    ∀ g : AdelicGL K r, (∀ v ∉ S, E v g ∈ W v) →
      u (leftQuotientMap (Z x) (N g)) = ∏ v ∈ S, F v (leftQuotientMap (T y v) (E v g))

theorem exists_kpRationalOrbitPair [LocallyCompactSpace G] [T2Space G]
    (x : RationalGL K r) (hx : IsRegularSemisimple x) :
    ∃ ν : ∀ v : V, Measure (LeftQuotient (T (B x) v)),
      (∀ v, (ν v).Regular ∧ ∀ g, MeasurePreserving (rightTranslate (T (B x) v) g) (ν v) (ν v)) ∧
      ∀ (u w : LeftQuotient (Z x) → ℂ) (F D : ∀ v : V, LeftQuotient (T (B x) v) → ℂ),
      HasKPRationalTensor hr x u (B x) F → HasKPRationalTensor hr x w (B x) D →
      ∀ (μ : Measure (LeftQuotient (Z x))) [IsFiniteMeasureOnCompacts μ],
      (∀ g, MeasurePreserving (rightTranslate (Z x) g) μ μ) →
      ∀ᶠ S : Finset V in atTop, ∃ m : ℂ,
        (∫ q, u q ∂μ) = m * (∏ v ∈ S, ∫ z, F v z ∂ν v) ∧
        (∫ q, w q ∂μ) = m * (∏ v ∈ S, ∫ z, D v z ∂ν v) := by
  have he : B x = (fun v => kpOrbitEval (K := K) (r := r) v (R x)) := by
    funext v
    exact (kpAdelicGLEval_rational r v x).symm
  rw [he]
  apply exists_kpOrbitPair hr (R x)
  intro v
  rw [← congrFun he v]
  exact hx.baseChange

end Langlands.KazhdanPatterson
