import Langlands.Covering.KazhdanPatterson.KPTraceSplitOrbit
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicSplit
import Langlands.Covering.KazhdanPatterson.KPTraceRegularMeasures
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.RegularCentralizer
import Langlands.BaseChange.Norm
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # A local criterion for equality of adelic orbital integrals -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory
open scoped NNReal Classical
open private commute_projected from Langlands.Covering.KazhdanPatterson.KPTraceRegularMeasures
open private singletonAt eval_singletonAt from Langlands.Covering.KazhdanPatterson.KPTraceAdelicSplit
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : ℕ} (v : Fin m ↪ KTheory.NumberFieldPlace K)
local notation "H" => AdelicGL.determinantNormOne K r
local notation "G" => AdelicGL K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "C" => twistedCentralizer (MonoidHom.id _)
local notation "L" => fun i => GeneralLinear r (KTheory.placeCompletion K (v i))
set_option quotPrecheck false
local notation "J" => (kpTraceHead v r).toMonoidHom.ker
local notation "D" => kpTraceAdelicSplit (r := r) v
local notation "B" => fun i => baseChange K (KTheory.placeCompletion K (v i)) r

private theorem closed_local [T2Space G] (i : Fin m) :
    Topology.IsClosedEmbedding (singletonAt r (v i)) := by
  have h : Function.LeftInverse (kpAdelicGLEval r (v i)) (singletonAt r (v i)) := by
    intro a
    rw [eval_singletonAt, Pi.mulSingle_eq_same]
  exact h.isClosedEmbedding ((continuous_apply i).comp (kpTraceHead v r).continuous)
    (singletonAt r (v i)).continuous

/-- Pair of factorizations on representatives with identical complementary function
and equal products of integrals for every regular right invariant local measure. -/
def kpTraceOrbitProductsAt (hr : r ≠ 0) (x : RationalGL K r) (z : ∀ i, (L) i)
    (F U : LeftQuotient (C (R x)) → ℂ) : Prop :=
  ∃ (f u : ∀ i, LeftQuotient (C (z i)) → ℂ) (ψ : J → ℂ),
    (∀ a : G, F (Quotient.mk _ ((kpTraceNormSplit hr).symm a).2) =
      (∏ i, f i (Quotient.mk _ (kpAdelicGLEval r (v i) a))) *
        ψ ((D).symm (a⁻¹ * (R x).val * a)).2) ∧
    (∀ a : G, U (Quotient.mk _ ((kpTraceNormSplit hr).symm a).2) =
      (∏ i, u i (Quotient.mk _ (kpAdelicGLEval r (v i) a))) *
        ψ ((D).symm (a⁻¹ * (R x).val * a)).2) ∧
    (∀ ν : ∀ i, Measure (LeftQuotient (C (z i))), (∀ i, (ν i).Regular) →
      (∀ i, ∀ g : (L) i, MeasurePreserving (rightTranslate _ g) (ν i) (ν i)) →
      (∏ i, ∫ z, f i z ∂ν i) = ∏ i, ∫ z, u i z ∂ν i)

/-- Use the local scalar extensions of the rational matrix for every centralizer. -/
def kpTraceOrbitProducts (hr : r ≠ 0) (x : RationalGL K r)
    (F U : LeftQuotient (C (R x)) → ℂ) : Prop :=
  kpTraceOrbitProductsAt v hr x (fun i => (B) i x) F U

set_option maxHeartbeats 1500000 in
theorem kpTraceOrbitProducts.integral_eq [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {hr : r ≠ 0} {x : RationalGL K r} (hx : IsRegularSemisimple x)
    {F U : LeftQuotient (C (R x)) → ℂ} (h : kpTraceOrbitProducts v hr x F U)
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) :
    (∫ z, F z ∂b.orbital) = ∫ z, U z ∂b.orbital := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : ∀ i, T2Space ((L) i) := fun i => (closed_local (r := r) v i).isEmbedding.t2Space
  have : ∀ i, LocallyCompactSpace ((L) i) := fun i => (closed_local (r := r) v i).locallyCompactSpace
  have : ∀ i, SecondCountableTopology ((L) i) := fun i =>
    (closed_local (r := r) v i).isEmbedding.secondCountableTopology
  let : ∀ i, MeasurableSpace ((L) i) := fun _ => borel _
  have : ∀ i, BorelSpace ((L) i) := fun _ => ⟨rfl⟩
  have hJ : IsClosed (J : Set G) := isClosed_singleton.preimage (kpTraceHead v r).continuous
  have := hJ.locallyCompactSpace
  have : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set G)
  let : MeasurableSpace J := borel _
  let : BorelSpace J := ⟨rfl⟩
  let γ := (R x).val
  let z := ((D).symm γ).1
  have he : γ = kpTraceNormSplit hr (1, R x) := (kpTraceNormSplit_one hr _).symm
  have hz : (fun i => (B) i x) = z := funext fun i => (kpTraceAdelicSplit_rational v x i).symm
  have hreg (i : Fin m) : IsRegularSemisimple (z i) := by
    rw [← hz]; exact isRegularSemisimple_baseChange hx
  have hC (i : Fin m) := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id (z i)
  have : ∀ i, LocallyCompactSpace (C (z i)) := fun i => (hC i).locallyCompactSpace
  have : ∀ i, SecondCountableTopology (C (z i)) := fun i =>
    TopologicalSpace.Subtype.secondCountableTopology (C (z i) : Set ((L) i))
  have : ∀ i, BorelSpace (C (z i)) := fun i => Subtype.borelSpace (· ∈ C (z i))
  let μi : ∀ i, Measure ((L) i) := fun _ => Measure.haar
  let Mi : ∀ i, Measure (C (z i)) := fun _ => Measure.haar
  have : ∀ i, (μi i).IsMulRightInvariant := fun i => generalLinear_haar_rightInvariant _ r (μi i)
  have hc (i : Fin m) (a b : C (z i)) : a * b = b * a := glCentralizer_mul_comm (hreg i) a b
  have : ∀ i, (Mi i).IsMulRightInvariant := fun i => ⟨fun a => by
    rw [show (· * a) = (a * ·) from funext fun b => hc i b a, map_mul_left_eq_self]⟩
  choose ν hν using fun i => compatibleMeasureExists _ (hC i) (μi i) (Mi i)
  let := b.rightInvariant
  let := b.finiteOnCompacts
  let := b.openPos
  have : b.centralizer.IsMulLeftInvariant := ⟨fun a => by
    rw [show (a * ·) = (· * a) from funext fun c =>
      Subtype.ext (commute_projected (MonoidHom.id H) _ x rfl hx a c).eq, map_mul_right_eq_self]⟩
  have : b.centralizer.IsHaarMeasure := ⟨⟩
  let : MeasurableSpace ℝ≥0ˣ := borel _
  let : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
  have : SecondCountableTopology ℝ≥0ˣ :=
    (Units.isEmbedding_val₀ : Topology.IsEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0)).secondCountableTopology
  have : LocallyCompactSpace ℝ≥0ˣ := by
    let : LocallyCompactSpace { a : ℝ // 0 < a } := (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace
    exact (Nonneg.unitsHomeomorphPos ℝ).isOpenEmbedding.locallyCompactSpace
  obtain ⟨νJ,hp⟩ := kpTraceSplitOrbit (kpTraceNormSplit hr) (R x) γ he D μ b.centralizer
    b.orbital b.orbital_compatible μi Mi ν hν hc
  unfold kpTraceOrbitProducts at h
  rw [hz] at h
  obtain ⟨f,u,ψ,hf,hu,hm⟩ := h
  let φ := twistedOrbitFunction (MonoidHom.id J) ((D).symm γ).2 ψ
  have ht (a : G) : φ (Quotient.mk _ ((D).symm a).2) = ψ ((D).symm (a⁻¹ * γ * a)).2 := by
    simp only [φ, twistedOrbitFunction_mk, MonoidHom.id_apply, map_mul, map_inv, Prod.snd_mul, Prod.snd_inv]
  rw [hp f φ F (fun a => by rw [ht]; exact hf a), hp u φ U (fun a => by rw [ht]; exact hu a),
    hm ν (fun i => (hν i).regular) (fun i => (hν i).right_invariant)]

end Langlands.KazhdanPatterson
