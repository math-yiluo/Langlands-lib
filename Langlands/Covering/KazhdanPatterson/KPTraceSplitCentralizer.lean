import Langlands.Covering.KazhdanPatterson.KPTraceGoodPowers
import Langlands.Covering.KazhdanPatterson.KPSplitCentreRationalGeometry
import Langlands.Group.OpenHomLeftQuotient

/-! # Centralizers of good powers modulo the split center -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open NormalizedTwoCocycle.Extension (projection)
open JacquetLanglands (IsRegularSemisimple)
open GeneralLinear (scalar)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (hr : r ≠ 0)

local notation "G" => (D.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "P" => kpSplitCentreQuotientProjection D hr
local notation "p" => kpNumberFieldAdelicProjection D
local notation "R" => adelicDeterminantNormOnePoint K r
local notation "C" => twistedCentralizer (MonoidHom.id _)

/-- The factor removed by the norm-one projection is trivial on commutators. -/
theorem kpTraceProjection_commutator (x y : D.cocycle.Extension) :
    (P ⁅q x, q y⁆).val = ⁅p x, p y⁆ := by
  rw [← map_commutatorElement, ← map_commutatorElement]
  apply kpSplitCentreQuotientProjection_val_of_normOne
  change AdelicBlockDeterminantCharacter.determinantNorm K r (p ⁅x, y⁆) = 1
  rw [map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact Commute.all _ _

/-- Goodness passes to the quotient by the lift of the split center. -/
theorem kpTraceGood_splitCentre {x : D.cocycle.Extension} (hx : IsGoodCoverElement p x) :
    IsGoodCoverElement P (q x) := by
  intro z hz
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) z
  refine Commute.map ?_ q
  apply hx
  rw [← commutatorElement_eq_one_iff_commute, ← kpTraceProjection_commutator D hr,
    map_commutatorElement, commutatorElement_eq_one_iff_commute.mpr hz]
  rfl

include hσ in
/-- The centralizer of the good lift of a central multiple of a regular power
is the preimage of the norm-one adelic centralizer of the root. -/
theorem kpTraceCentralizer_eq_comap (a : Kˣ) (x : GeneralLinear r K)
    (hx : IsRegularSemisimple (x ^ n)) (hg : IsGoodCoverElement p (σ (scalar a * x ^ n))) :
    C (q (σ (scalar a * x ^ n))) = (C (R x)).comap P := by
  let g := scalar a * x ^ n
  have he (y : G) : Commute (P y) (P (q (σ g))) ↔ Commute (P y) (R x) := by
    rw [← commute_map_iff (AdelicGL.determinantNormOne K r).subtype_injective,
      ← commute_map_iff (AdelicGL.determinantNormOne K r).subtype_injective]
    change Commute (P y).val (P (q (σ g))).val ↔ Commute (P y).val (AdelicGL.rational K r x)
    rw [kpSplitCentreQuotientProjection_rational D σ hσ hr, show g = scalar a * x ^ n from rfl, map_mul, map_pow]
    have hz : Commute (P y).val (AdelicGL.rational K r (scalar a)) := by
      change Commute _ (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) (scalar a))
      rw [Matrix.GeneralLinearGroup.map_scalar]
      exact (Matrix.GeneralLinearGroup.scalar_commute _ _).symm
    rw [← commute_rational_pow_iff hx]
    exact ⟨fun h => mul_left_cancel (a := AdelicGL.rational K r (scalar a)) (by rw [← mul_assoc, ← hz.eq, mul_assoc, h.eq,
      mul_assoc]), fun h => hz.mul_right h⟩
  ext y
  rw [Subgroup.mem_comap, twistedCentralizer_id, twistedCentralizer_id,
    Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => (he y).mp ((show Commute y (q (σ g)) from h).map P),
    fun h => kpTraceGood_splitCentre D hr hg y ((he y).mpr h)⟩

open private rational_image from Langlands.Covering.KazhdanPatterson.KPSplitCentreRationalGeometry

include hσ in
theorem kpTraceCentralizer_map_rational (a : Kˣ) (x : GeneralLinear r K)
    (hx : IsRegularSemisimple (x ^ n)) (hg : IsGoodCoverElement p (σ (scalar a * x ^ n))) :
    (Γ ⊓ C (q (σ (scalar a * x ^ n)))).map P =
      adelicDeterminantNormOneRational K r ⊓ C (R x) := by
  rw [kpTraceCentralizer_eq_comap D σ hσ hr a x hx hg, ← rational_image D σ hσ hr]
  ext y
  constructor
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, h⟩
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact ⟨z, ⟨hz, h⟩, rfl⟩

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

/-- Orbit space comparison induced by the open projection to norm one. -/
def kpTraceOrbitHomeomorph (a : Kˣ) (x : GeneralLinear r K)
    (hx : IsRegularSemisimple (x ^ n)) (hg : IsGoodCoverElement p (σ (scalar a * x ^ n))) :
    letI := D.adelicTopology
    LeftQuotient (C (q (σ (scalar a * x ^ n)))) ≃ₜ LeftQuotient (C (R x)) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have hp := kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ hr
  refine leftQuotientHomeomorphOfOpenHom P _ _ (kpTraceCentralizer_eq_comap D σ hσ hr a x hx hg)
    hp.continuous hp.isOpenMap ?_
  intro y
  obtain ⟨z, rfl⟩ := hp.surjective y
  exact ⟨z, by rw [mul_inv_cancel]; exact Subgroup.one_mem _⟩

end Langlands.KazhdanPatterson
