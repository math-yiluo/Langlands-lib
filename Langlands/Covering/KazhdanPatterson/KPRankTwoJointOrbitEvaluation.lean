import Langlands.Covering.KazhdanPatterson.KPRankTwoJointOrbitMeasure
import Langlands.Covering.KazhdanPatterson.KPJointWeightedOrbit
import Langlands.Covering.KazhdanPatterson.KPTraceTailProduct
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global
open scoped Classical
open private integral_joint_prod weyl_prod from Langlands.Covering.KazhdanPatterson.KPJointWeightedOrbit
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ} (S : Finset (FinitePlace K))
local notation "V" => KTheory.NumberFieldPlace K
local notation "I" => NumberField.InfinitePlace K
local notation "G" => AdelicGL K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "C" => twistedCentralizer (MonoidHom.id _)
local notation "T" => kpSelectedCoverPlaces S
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "E" => kpAdelicGLEval r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "X" => RationalGL K r

/-- Local conjugators modulo the centralizer of the base change of `x`. -/
abbrev OrbitCoordinate (x : X) (w : V) := LeftQuotient (C ((B) w x))

/-- Factorization of an orbital function on full adelic conjugators. -/
def JointOrbitFactors (hr : r ≠ 0) (x : X)
    (a : (∀ v : I, OrbitCoordinate x (.inr v)) → ℂ)
    (f : ∀ v : FinitePlace K, OrbitCoordinate x (.inl v) → ℂ)
    (F : LeftQuotient (C (R x)) → ℂ) : Prop :=
  ∀ g : G, F (Quotient.mk _ ((kpTraceNormSplit hr).symm g).2) =
    a (fun v => Quotient.mk _ (E (.inr v) g)) * (∏ v ∈ S, f v (Quotient.mk _ (E (.inl v) g))) *
      kpTraceTailIndicator S (g⁻¹ * (R x).val * g)

/-- The two kinds of local factors with their Weyl multipliers. The rational matrix
`y` provides the multipliers, while the orbit coordinates always refer to `x`. -/
def infiniteOrbitFactor {x : X} (y : X) (ν : ∀ v : I, Measure (OrbitCoordinate x (.inr v)))
    (a : (∀ v : I, OrbitCoordinate x (.inr v)) → ℂ) : ℂ :=
  (∏ v : I, (kpTracePlaceWeyl y (.inr v) : ℂ)) * ∫ q, a q ∂Measure.pi ν

def finiteOrbitFactor {x : X} (y : X) (v : FinitePlace K) (ν : Measure (OrbitCoordinate x (.inl v)))
    (f : OrbitCoordinate x (.inl v) → ℂ) : ℂ :=
  (kpTracePlaceWeyl y (.inl v) : ℂ) * ∫ q, f q ∂ν

/-- A common evaluation rule for arbitrary local functions, including weighted ones. -/
def JointOrbitEvaluation (hr : r ≠ 0) (x : X) (η : Measure (LeftQuotient (C (R x))))
    (ν : ∀ v : I, Measure (OrbitCoordinate x (.inr v)))
    (ρ : ∀ v : S, Measure (OrbitCoordinate x (.inl v.val))) (c : ℂ) : Prop :=
  ∀ (y : X) (hy : IsRegularSemisimple y), kpTraceWeylSupport y hy ⊆ S →
    ∀ a f F, JointOrbitFactors S hr x a f F →
      (∫ q, F q ∂η) = infiniteOrbitFactor y ν a *
        (∏ v : S, finiteOrbitFactor y v.val (ρ v) (f v.val)) * c

/-- Keep the local measures fixed when changing the weighted place or the Weyl factors. -/
theorem exists_jointOrbitEvaluation [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (hr : r ≠ 0) {x : X} (hx : IsRegularSemisimple x)
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) :
    ∃ (ν : ∀ v : I, Measure (LeftQuotient (C ((B) (.inr v) x))))
      (ρ : ∀ v : S, Measure (LeftQuotient (C ((B) (.inl v.val) x)))) (c : ℂ),
      (∀ v : I, (ν v).Regular) ∧
      (∀ v : I, ∀ g : (L) (.inr v), MeasurePreserving (rightTranslate (C ((B) (.inr v) x)) g) (ν v) (ν v)) ∧
      (∀ v : S, (ρ v).Regular) ∧
      (∀ v : S, ∀ g : (L) (.inl v.val), MeasurePreserving (rightTranslate (C ((B) (.inl v.val) x)) g) (ρ v) (ρ v)) ∧
      JointOrbitEvaluation S hr x b.orbital ν ρ c := by
  obtain ⟨ν₀,hreg,hright,hσ,hp⟩ := jointOrbitMeasure (kpJointPlaces S) hr hx b
  obtain ⟨c,hc⟩ := hp (kpTraceTailIndicator S) (fun a b hab =>
    kpTraceTailIndicator_congr S a b (fun w hw => hab w (by
      rintro ⟨i,rfl⟩
      exact hw (kpJointPlaces_mem S i))))
  refine ⟨fun v => ν₀ (.inl v),fun v => ν₀ (.inr v),c,fun v => hreg (.inl v),
    fun v => hright (.inl v),fun v => hreg (.inr v),fun v => hright (.inr v),?_⟩
  intro y hy hs a f F hF
  have he := hc (fun q => a (fun v => q (.inl v)) * ∏ v : S, f v.val (q (.inr v))) F (by
    intro g
    dsimp only
    rw [hF g, ← Finset.prod_attach S (fun v => f v (Quotient.mk _ (E (.inl v) g))),
      Finset.univ_eq_attach]
    rfl)
  rw [integral_joint_prod ν₀ a (fun v => f v.val)] at he
  simp only [infiniteOrbitFactor, finiteOrbitFactor, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm, weyl_prod S hy hs, one_mul]
  exact he

end Langlands.KazhdanPatterson.RankTwoMoments
