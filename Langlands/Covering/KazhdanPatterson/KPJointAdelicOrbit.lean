import Langlands.Covering.KazhdanPatterson.KPJointOrbitProduct
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicOrbit
import Langlands.TraceFormula.AdelicOrbitalSplit

/-! # Joint orbital comparison over a finite family of places -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory
open scoped NNReal Classical
open private commute_projected from Langlands.Covering.KazhdanPatterson.KPTraceRegularMeasures
open private closed_local from Langlands.Covering.KazhdanPatterson.KPTraceAdelicOrbit
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {ι : Type} [Fintype ι] (v : ι ↪ KTheory.NumberFieldPlace K)
local notation "H" => AdelicGL.determinantNormOne K r
local notation "G" => AdelicGL K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "C" => twistedCentralizer (MonoidHom.id _)
local notation "L" => fun i => GeneralLinear r (KTheory.placeCompletion K (v i))
set_option quotPrecheck false
local notation "e" => (Fintype.equivFin ι).symm
local notation "w" => ((e).toEmbedding.trans v)
local notation "J" => (kpTraceHead w r).toMonoidHom.ker
local notation "B" => fun i => baseChange K (KTheory.placeCompletion K (v i)) r

/-- The selected factors indexed directly by the given finite family of places. -/
def kpJointAdelicSplit : (∀ i, (L) i) × J ≃ₜ* G :=
  (prodCongrLeftContinuousMulEquiv (piCongrLeftContinuousMulEquiv (Y := L) e).symm).trans
    (kpTraceAdelicSplit w)

local notation "D" => kpJointAdelicSplit (r := r) v

theorem kpJointAdelicSplit_fst (g : G) (i : ι) :
    ((D).symm g).1 i = kpAdelicGLEval r (v i) g := by
  obtain ⟨j, rfl⟩ := (e).surjective i
  exact piCongrLeftContinuousMulEquiv_apply_apply (Y := L) e ((kpTraceAdelicSplit w).symm g).1 j

theorem kpJointAdelicSplit_snd (g : G) (u : KTheory.NumberFieldPlace K) (hu : u ∉ Set.range v) :
    kpAdelicGLEval r u ((D).symm g).2.val = kpAdelicGLEval r u g := by
  apply kpTraceAdelicSplit_snd w g u
  rintro ⟨i, rfl⟩
  exact hu ⟨e i,rfl⟩

/-- Factorization through a joint function on the selected quotients and a common
complementary function, with equality for all regular invariant local measures. -/
def kpJointOrbitProductsAt (hr : r ≠ 0) (x : RationalGL K r) (z : ∀ i, (L) i)
    (F U : LeftQuotient (C (R x)) → ℂ) : Prop :=
  ∃ (f u : (∀ i, LeftQuotient (C (z i))) → ℂ) (ψ : J → ℂ),
    (∀ a : G, F (Quotient.mk _ ((kpTraceNormSplit hr).symm a).2) =
      f (fun i => Quotient.mk _ (kpAdelicGLEval r (v i) a)) *
        ψ ((D).symm (a⁻¹ * (R x).val * a)).2) ∧
    (∀ a : G, U (Quotient.mk _ ((kpTraceNormSplit hr).symm a).2) =
      u (fun i => Quotient.mk _ (kpAdelicGLEval r (v i) a)) *
        ψ ((D).symm (a⁻¹ * (R x).val * a)).2) ∧
    (∀ ν : ∀ i, Measure (LeftQuotient (C (z i))), (∀ i, (ν i).Regular) →
      (∀ i, ∀ g : (L) i, MeasurePreserving (rightTranslate _ g) (ν i) (ν i)) →
      (∀ i, SigmaFinite (ν i)) →
      (∫ t, f t ∂Measure.pi ν) = ∫ t, u t ∂Measure.pi ν)

/-- Use the local scalar extensions of the rational matrix for every centralizer. -/
def kpJointOrbitProducts (hr : r ≠ 0) (x : RationalGL K r)
    (F U : LeftQuotient (C (R x)) → ℂ) : Prop :=
  kpJointOrbitProductsAt v hr x (fun i => (B) i x) F U

set_option maxHeartbeats 1500000 in
theorem kpJointOrbitProducts.integral_eq [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {hr : r ≠ 0} {x : RationalGL K r} (hx : IsRegularSemisimple x)
    {F U : LeftQuotient (C (R x)) → ℂ} (h : kpJointOrbitProducts v hr x F U)
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) :
    (∫ z, F z ∂b.orbital) = ∫ z, U z ∂b.orbital := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hlocal (i : ι) : T2Space ((L) i) ∧ LocallyCompactSpace ((L) i) ∧ SecondCountableTopology ((L) i) := by
    obtain ⟨j, rfl⟩ := (e).surjective i
    have hc := closed_local (r := r) w j
    exact ⟨hc.isEmbedding.t2Space, hc.locallyCompactSpace, hc.isEmbedding.secondCountableTopology⟩
  have : ∀ i, T2Space ((L) i) := fun i => (hlocal i).1
  have : ∀ i, LocallyCompactSpace ((L) i) := fun i => (hlocal i).2.1
  have : ∀ i, SecondCountableTopology ((L) i) := fun i =>
    (hlocal i).2.2
  let : ∀ i, MeasurableSpace ((L) i) := fun _ => borel _
  have : ∀ i, BorelSpace ((L) i) := fun _ => ⟨rfl⟩
  have : ∀ j, T2Space (GeneralLinear r (KTheory.placeCompletion K (w j))) :=
    fun j => (hlocal (e j)).1
  have hJ : IsClosed (J : Set G) := isClosed_singleton.preimage (kpTraceHead w r).continuous
  have := hJ.locallyCompactSpace
  have : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set G)
  let : MeasurableSpace J := borel _
  let : BorelSpace J := ⟨rfl⟩
  let γ := (R x).val
  let z := ((D).symm γ).1
  have he : γ = kpTraceNormSplit hr (1, R x) := (kpTraceNormSplit_one hr _).symm
  have hz : (fun i => (B) i x) = z := by
    funext i
    exact (kpAdelicGLEval_rational r (v i) x).symm.trans (kpJointAdelicSplit_fst v γ i).symm
  have hreg (i : ι) : IsRegularSemisimple (z i) := by
    rw [← hz]; exact isRegularSemisimple_baseChange hx
  have hC (i : ι) := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id (z i)
  have : ∀ i, LocallyCompactSpace (C (z i)) := fun i => (hC i).locallyCompactSpace
  have : ∀ i, SecondCountableTopology (C (z i)) := fun i =>
    TopologicalSpace.Subtype.secondCountableTopology (C (z i) : Set ((L) i))
  have : ∀ i, BorelSpace (C (z i)) := fun i => Subtype.borelSpace (· ∈ C (z i))
  let μi : ∀ i, Measure ((L) i) := fun _ => Measure.haar
  let Mi : ∀ i, Measure (C (z i)) := fun _ => Measure.haar
  have : ∀ i, (μi i).IsMulRightInvariant := fun i => generalLinear_haar_rightInvariant _ r (μi i)
  have hc (i : ι) (a b : C (z i)) : a * b = b * a := glCentralizer_mul_comm (hreg i) a b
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
  obtain ⟨νJ,hp⟩ := kpJointSplitOrbit (kpTraceNormSplit hr) (R x) γ he D μ b.centralizer
    b.orbital b.orbital_compatible μi Mi ν hν
  unfold kpJointOrbitProducts at h
  rw [hz] at h
  obtain ⟨f,u,ψ,hf,hu,hm⟩ := h
  let φ := twistedOrbitFunction (MonoidHom.id J) ((D).symm γ).2 ψ
  have ht (a : G) : φ (Quotient.mk _ ((D).symm a).2) = ψ ((D).symm (a⁻¹ * γ * a)).2 := by
    simp only [φ, twistedOrbitFunction_mk, MonoidHom.id_apply, map_mul, map_inv, Prod.snd_mul, Prod.snd_inv]
  have hfsts (a : G) : ((D).symm a).1 = fun i => kpAdelicGLEval r (v i) a :=
    funext (kpJointAdelicSplit_fst v a)
  have : ∀ i, (ν i).Regular := fun i => (hν i).regular
  have : ∀ i, SecondCountableTopology (LeftQuotient (C (z i))) := fun i =>
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap _)
  have : ∀ i, LocallyCompactSpace (LeftQuotient (C (z i))) := fun i =>
    IsOpenQuotientMap.locallyCompactSpace (leftQuotient_isOpenQuotientMap _)
  rw [hp f φ F (fun a => by rw [ht a, hfsts a]; exact hf a),
    hp u φ U (fun a => by rw [ht a, hfsts a]; exact hu a),
    hm ν (fun i => (hν i).regular) (fun i => (hν i).right_invariant) (fun _ => inferInstance)]

end Langlands.KazhdanPatterson
