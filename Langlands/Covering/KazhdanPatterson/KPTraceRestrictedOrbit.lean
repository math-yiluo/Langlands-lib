import Langlands.Covering.KazhdanPatterson.KPTraceWeightedOrbit
import Langlands.Covering.KazhdanPatterson.KPTraceTailProduct
import Langlands.Covering.KazhdanPatterson.KPTraceGoodTerm
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralStatement

/-! # Restricted product tests on a regular power orbit -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global Filter KTheory
open NormalizedTwoCocycle.Extension (projection sectionMap)
open GeneralLinear (scalar)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {A : Type*} [CommGroup A] {n : ℕ}
local notation "C" => twistedCentralizer (MonoidHom.id _)

section Local
variable {G : Type*} [Group G] (τ : CentralTwoCocycle G A)
local notation "π" => projection τ
local notation "s" => sectionMap τ

/-- The integrand of the covering orbital integral on the root centralizer quotient. -/
def kpTraceCoverOrbit (x : G) (z : τ.Extension) (u : τ.Extension → ℂ)
    (q : LeftQuotient (C x)) : ℂ :=
  u ((s (Quotient.out q))⁻¹ * z * s (Quotient.out q))

private theorem conjugate_lift (hA : ∀ a : A, a ^ n = 1) {x : G} {z : τ.Extension}
    (hz : π z = x ^ n) (g : τ.Extension) :
    g⁻¹ * z * g = z * (s x ^ n)⁻¹ * kpNthPowerLift τ n ((π g)⁻¹ * x * π g) := by
  have hk : z * (s x ^ n)⁻¹ ∈ (π).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hz,
      NormalizedTwoCocycle.Extension.projection_sectionMap, mul_inv_cancel]
  have hc := Subgroup.mem_center_iff.mp (τ.ker_projection_le_center hk) g⁻¹
  have hp := pow_eq_kpNthPowerLift τ hA (g⁻¹ * s x * g)
  rw [map_mul, map_mul, map_inv, NormalizedTwoCocycle.Extension.projection_sectionMap] at hp
  have he := conj_pow (a := g⁻¹) (b := s x) (i := n)
  rw [inv_inv] at he
  rw [← hp, he, ← mul_assoc, ← mul_assoc, ← hc]
  group

theorem kpTraceCoverOrbit_mk (hA : ∀ a : A, a ^ n = 1) {x : G} {z : τ.Extension}
    (hz : π z = x ^ n) (u : τ.Extension → ℂ) (g : τ.Extension) :
    kpTraceCoverOrbit τ x z u (Quotient.mk _ (π g)) = u (g⁻¹ * z * g) := by
  let q : LeftQuotient (C x) := Quotient.mk _ (π g)
  have h : (Quotient.out q)⁻¹ * x * Quotient.out q = (π g)⁻¹ * x * π g := by
    have he := twistedOrbitFunction_mk (MonoidHom.id G) x id (Quotient.out q)
    rw [Quotient.out_eq] at he
    exact he.symm
  change u ((s (Quotient.out q))⁻¹ * z * s (Quotient.out q)) = _
  rw [conjugate_lift τ hA hz, conjugate_lift τ hA hz g,
    NormalizedTwoCocycle.Extension.projection_sectionMap, h]
end Local

variable {K : Type} [Field K] [NumberField K] [NeZero n] {r : ℕ}
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (hr : r ≠ 0)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (S : Finset (FinitePlace K))

local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "T" => kpSelectedCoverPlaces S
local notation "E" => kpAdelicGLEval r
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings w)
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "p" => kpNumberFieldAdelicProjection D

private theorem normalize_conj (x : RationalGL K r) (a : G) :
    ((kpTraceNormSplit hr).symm (a⁻¹ * (R x).val * a)).2 =
      (((kpTraceNormSplit hr).symm a).2)⁻¹ * R x * ((kpTraceNormSplit hr).symm a).2 := by
  have he : (kpTraceNormSplit hr).symm (R x).val = (1, R x) := by
    rw [← kpTraceNormSplit_one hr (R x)]
    exact (kpTraceNormSplit hr).symm_apply_apply _
  rw [map_mul, map_mul, map_inv, he]
  rfl

set_option maxHeartbeats 1400000 in
/-- Compare the two adelic orbital integrals of restricted products. The equality at
selected places uses the root centralizer on both sides. -/
theorem kpTrace_restricted_orbit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (hA : ∀ a : A, a ^ n = 1) (ε : A →* ℂˣ) {x : RationalGL K r}
    (hx : IsRegularSemisimple x) (hy : IsRegularSemisimple (x ^ n))
    (hg : IsGoodCoverElement p (σ (scalar 1 * x ^ n)))
    (z : D.RestrictedLocalCovers) (hz : D.coverMap z = σ (x ^ n))
    (hs : kpTraceWeylSupport x hx ∪ kpTraceWeylSupport (x ^ n) hy ⊆ S)
    (ht : kpTraceTailAgreement D S ε x z)
    (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, (D.localCocycle w).Extension → ℂ)
    (hf : ∀ w ∉ T, ∀ b, f w b = if b ∈ (I) w then 1 else 0)
    (hu : ∀ w ∉ T, u w = kpTraceTailUnit D ε w)
    (F : H → ℂ) (U : M → ℂ)
    (hF : ∀ a : G, F (((kpTraceNormSplit hr).symm a).2) = ∏ᶠ w, f w (E w a))
    (hU : ∀ a : D.RestrictedLocalCovers, U (q (D.coverMap a)) = ∏ᶠ w, u w (a w))
    (hm : ∀ w ∈ T, ∀ ν : Measure (LeftQuotient (C ((B) w x))), ν.Regular →
      (∀ g : (L) w, MeasurePreserving (rightTranslate _ g) ν ν) →
      (kpTracePlaceWeyl x w : ℂ) * orbitalIntegral ((B) w x) ν (f w) =
        (kpTracePlaceWeyl (x ^ n) w : ℂ) *
          coverOrbitalIntegral (D.localCocycle w) ((B) w x) (z w) ν (u w))
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) :
    (∫ y, kpTraceProjectedOrbit D σ hσ hr hOpen hπ 1 x hy hg U y ∂b.orbital) =
      ∫ y, twistedOrbitFunction (MonoidHom.id _) (R x) F y ∂b.orbital := by
  symm
  refine kpTraceOrbitProducts.integral_eq (kpTracePlaces S) (hr := hr) hx ?_ b
  refine kpTraceOrbitProducts.of_weyl S hx hy hs
    (fun w => twistedOrbitFunction (MonoidHom.id _) ((B) w x) (f w))
    (fun w => kpTraceCoverOrbit (D.localCocycle w) ((B) w x) (z w) (u w))
    (kpTraceTailIndicator S) (kpTraceTailIndicator_congr S) ?_ ?_ hm
  · intro a
    rw [twistedOrbitFunction_mk, MonoidHom.id_apply, ← normalize_conj, hF,
      kpTraceTailProduct_eq S _ _ (fun w hw => hf w hw _)]
    congr 1
    apply Finset.prod_congr rfl
    intro w _
    change f w (E w (a⁻¹ * AdelicGL.rational K r x * a)) = _
    rw [map_mul, map_mul, map_inv, kpAdelicGLEval_rational]
    rfl
  · intro a
    obtain ⟨y,hy'⟩ := kpNumberFieldAdelicProjection_surjective D a
    obtain ⟨g,rfl⟩ := D.coverMap_surjective y
    have he : ((kpTraceNormSplit hr).symm a).2 = kpSplitCentreQuotientProjection D hr (q (D.coverMap g)) := by
      rw [← hy']; rfl
    rw [he]
    refine (kpTraceProjectedOrbit_mk D σ hσ hr hOpen hπ 1 x hy hg U (q (D.coverMap g))).trans ?_
    rw [map_one, one_mul, ← hz, ← map_inv, ← map_mul, ← map_mul,
      ← map_inv, ← map_mul, ← map_mul, hU]
    rw [kpTraceTailAgreement.product D S ht g a hy' _ (fun w hw => by rw [hu w hw]; rfl)]
    congr 1
    apply Finset.prod_congr rfl
    intro w _
    have hp : projection (D.localCocycle w) (z w) = ((B) w x) ^ n := by
      change (z w).right = _
      rw [← kpAdelicGLEval_projection_coverMap D, hz, hσ, kpAdelicGLEval_rational, ← map_pow]
      rfl
    rw [← hy', kpAdelicGLEval_projection_coverMap]
    exact (kpTraceCoverOrbit_mk _ hA hp (u w) (g w)).symm

end Langlands.KazhdanPatterson
