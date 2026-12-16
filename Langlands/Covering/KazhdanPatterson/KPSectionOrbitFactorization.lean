import Langlands.Covering.KazhdanPatterson.KPTraceWeightedOrbit
import Langlands.Covering.KazhdanPatterson.KPTraceTailProduct

/-! # Simultaneous factorization of adelic orbital integrals -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory
open scoped NNReal Classical
open private commute_projected from Langlands.Covering.KazhdanPatterson.KPTraceRegularMeasures
open private closed_local from Langlands.Covering.KazhdanPatterson.KPTraceAdelicOrbit
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : ℕ} (v : Fin m ↪ KTheory.NumberFieldPlace K)
variable (S : Finset (FinitePlace K))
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
local notation "T" => kpSelectedCoverPlaces S
local notation "e" => kpTracePlaces S
local notation "V" => KTheory.NumberFieldPlace K
local notation "X" => RationalGL K r
local notation "Z" => fun w => baseChange K (KTheory.placeCompletion K w) r

private def FactorsAt (hr : r ≠ 0) (x : X) (z : ∀ i, (L) i) (ψ : G → ℂ)
    (ω : Measure (LeftQuotient (C (R x)))) : Prop :=
  ∃ (ν : ∀ i, Measure (LeftQuotient (C (z i)))) (a : ℂ),
    (∀ i, ν i ≠ 0 ∧ (ν i).Regular ∧
      ∀ g, MeasurePreserving (rightTranslate _ g) (ν i) (ν i)) ∧
    ∀ (f : ∀ i, LeftQuotient (C (z i)) → ℂ) (F : LeftQuotient (C (R x)) → ℂ),
      (∀ g : G, F (Quotient.mk _ ((kpTraceNormSplit hr).symm g).2) =
        (∏ i, f i (Quotient.mk _ (kpAdelicGLEval r (v i) g))) * ψ (g⁻¹ * (R x).val * g)) →
      (∫ q, F q ∂ω) = (∏ i, ∫ q, f i q ∂ν i) * a

set_option maxHeartbeats 1600000 in
private theorem factorsAt [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (hr : r ≠ 0) {x : X} (hx : IsRegularSemisimple x)
    (ψ : G → ℂ) (hψ : ∀ g h : G, (∀ w ∉ Set.range v, kpAdelicGLEval r w g = kpAdelicGLEval r w h) →
      ψ g = ψ h) (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) :
    FactorsAt v hr x (fun i => (B) i x) ψ b.orbital := by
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
  rw [hz]
  let φ := twistedOrbitFunction (MonoidHom.id J) ((D).symm γ).2 (fun j => ψ j.val)
  have ht (a : G) : φ (Quotient.mk _ ((D).symm a).2) = ψ (a⁻¹ * γ * a) := by
    simp only [φ, twistedOrbitFunction_mk, MonoidHom.id_apply]
    have heq : ((D).symm a).2⁻¹ * ((D).symm γ).2 * ((D).symm a).2 =
        ((D).symm (a⁻¹ * γ * a)).2 := by rw [map_mul, map_mul, map_inv]; rfl
    rw [heq]
    exact hψ _ _ (kpTraceAdelicSplit_snd v _)
  refine ⟨ν, ∫ q, φ q ∂νJ, fun i => ⟨(hν i).nonzero, (hν i).regular, (hν i).right_invariant⟩, ?_⟩
  intro f F hF
  exact hp f φ F (fun a => by rw [ht]; exact hF a)

private theorem extend_family {ι β : Type} {M : β → Type} [∀ j, Zero (M j)]
    (i : ι ↪ β) (f : ∀ j, M (i j)) : ∃ g : ∀ j, M j, ∀ j, g (i j) = f j := by
  let g (j : β) : M j := if h : j ∈ Set.range i then h.choose_spec ▸ f h.choose else 0
  refine ⟨g, fun j => ?_⟩
  have h : i j ∈ Set.range i := ⟨j, rfl⟩
  have aux (k : ι) (h' : i k = i j) : (h' ▸ f k : M (i j)) = f j := by
    obtain rfl := i.injective h'
    rfl
  exact (dite_eq_left h).trans (aux h.choose h.choose_spec)

/-- One choice of local measures and a common scalar works for all functions on
the orbital quotient which split with the standard integrality condition outside
the selected places. The Weyl factors can come from any regular rational matrix
whose Weyl support lies in the selected set. -/
def KPSectionOrbitFactorization (hr : r ≠ 0) (x : X)
    (ω : Measure (LeftQuotient (C (R x)))) : Prop :=
  ∃ (ν : ∀ w : V, Measure (LeftQuotient (C ((Z) w x)))) (a : ℂ),
    (∀ w ∈ T, ν w ≠ 0 ∧ (ν w).Regular ∧
      ∀ g, MeasurePreserving (rightTranslate _ g) (ν w) (ν w)) ∧
    ∀ (f : ∀ w : V, LeftQuotient (C ((Z) w x)) → ℂ) (F : LeftQuotient (C (R x)) → ℂ),
      (∀ g : G, F (Quotient.mk _ ((kpTraceNormSplit hr).symm g).2) =
        (∏ w ∈ T, f w (Quotient.mk _ (kpAdelicGLEval r w g))) *
          kpTraceTailIndicator S (g⁻¹ * (R x).val * g)) →
      ∀ (y : X) (hy : IsRegularSemisimple y), kpTraceWeylSupport y hy ⊆ S →
        (∫ q, F q ∂ω) = (∏ w ∈ T, (kpTracePlaceWeyl y w : ℂ) * ∫ q, f w q ∂ν w) * a

set_option maxHeartbeats 900000 in
/-- Factor through a finite set of places, keeping the complementary integral
and the nonzero local quotient measures independent of the integrand. -/
theorem kpSectionOrbitFactorization [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (hr : r ≠ 0) {x : X} (hx : IsRegularSemisimple x)
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) :
    KPSectionOrbitFactorization S hr x b.orbital := by
  have hψ (g h : G) (he : ∀ w ∉ Set.range e, kpAdelicGLEval r w g = kpAdelicGLEval r w h) :
      kpTraceTailIndicator S g = kpTraceTailIndicator S h := by
    refine kpTraceTailIndicator_congr S g h (fun w hw => he w ?_)
    rintro ⟨i, rfl⟩
    exact hw (kpTracePlaces_mem S i)
  obtain ⟨m, a, hm, hh⟩ := factorsAt e hr hx _ hψ b
  obtain ⟨ν, hν⟩ := extend_family (M := fun w : V => Measure (LeftQuotient (C ((Z) w x)))) e m
  refine ⟨ν, a, ?_, ?_⟩
  · intro w hw
    let i := (T).equivFin ⟨w, hw⟩
    have hi : e i = w := congrArg Subtype.val ((T).equivFin.symm_apply_apply ⟨w, hw⟩)
    rw [← hi, hν]
    exact hm i
  · intro f F hF y hy hs
    have hW := kpTracePlaces_weyl S hy hs
    rw [kpTracePlaces_prod S (fun w => (kpTracePlaceWeyl y w : ℂ))] at hW
    rw [Finset.prod_mul_distrib, hW, one_mul, ← kpTracePlaces_prod]
    refine (hh (fun i => f (e i)) F ?_).trans ?_
    · intro g
      rw [hF, ← kpTracePlaces_prod]
    · congr 1
      exact Finset.prod_congr rfl (fun i _ => by rw [hν])

end Langlands.KazhdanPatterson
