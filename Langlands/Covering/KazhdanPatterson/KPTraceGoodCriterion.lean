import Langlands.Covering.KazhdanPatterson.KPTraceGoodPowers

/-! # A determinant criterion for good rational lifts -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar scalarToCenter)
open Langlands.Global NumberField KTheory Filter IsDedekindDomain JacquetLanglands BaseChange
open NormalizedTwoCocycle.Extension (projection)
open GlobalClassFieldTheory.Reciprocity
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel

/-- Remove the scalar determined by the determinant from a rational matrix. -/
def kpTraceRationalNormalize {K : Type*} [Field K] {r : ℕ} (c : ℤ) (g : GeneralLinear r K) :
    GeneralLinear r K := scalar (traceDeterminantScalar c g)⁻¹ * g

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

namespace WeilHilbertSymbol

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "P" => kpNumberFieldAdelicProjection D₀
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)

variable (v : HeightOneSpectrum (𝓞 K))

set_option quotPrecheck false in
local notation "L" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c hc ρ

open private kpFinitePlaceHilbertPairing_radical from
  Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots
open private constant_mem_torusRadical_iff from Langlands.Covering.KazhdanPatterson.CoverCenter

set_option maxHeartbeats 1200000 in
include hcoeff in
theorem local_power_of_central_scalar (hr : 0 < r) (σ : RationalGL K r →* E)
    (hσ : ∀ g, P (σ g) = AdelicGL.rational K r g) {a : Kˣ}
    (ha : a ∈ kpTraceRationalCentralScalars σ) :
    Units.map (algebraMap K L).toMonoidHom a ∈ kpTraceCentralScalars Lˣ n r c := by
  have hz : σ (scalar a) ∈ Subgroup.center E := ha
  have hgood : IsGoodCoverElement P (σ (scalar a)) := fun y _ => Subgroup.mem_center_iff.mp hz y
  obtain ⟨t, ht, ht'⟩ := exists_good_twisted_of_good hζ c hc ρ hJ s hs v _ hgood (hσ _)
  let u := Units.map (algebraMap K L).toMonoidHom a
  have hu : t.right = scalar u := by
    rw [ht, baseChange, Matrix.GeneralLinearGroup.map_scalar]
    rfl
  have hc' : t ∈ Subgroup.center (T).Extension := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply ht' y
    change Commute y.right t.right
    rw [hu]
    exact (Matrix.GeneralLinearGroup.scalar_commute _ _).symm
  have hd : ∀ u w : Fin r → Lˣ, T (GeneralLinear.Iwasawa.diagonalUnits u,
      GeneralLinear.Iwasawa.diagonalUnits w) = torusPairing (kpFinitePlaceHilbertPairing hζ v) c u w := by
    intro u w
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v u w
  rw [scalarLift_mem_center_iff T (kpFinitePlaceHilbertPairing hζ v) c hd n
    (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v) t u hu,
    constant_mem_torusRadical_iff _ _ hr (kpFinitePlaceHilbertPairing_swap hζ v),
    kpFinitePlaceHilbertPairing_radical] at hc'
  exact mem_kpTraceCentralScalars.mpr hc'

include hcoeff in
theorem kpTraceRationalCentralScalars_eq (hr : 0 < r) (σ : RationalGL K r →* E)
    (hσ : ∀ g, P (σ g) = AdelicGL.rational K r g) :
    kpTraceRationalCentralScalars σ = kpTraceCentralScalars Kˣ n r c := by
  refine le_antisymm ?_ (kpTraceCentralScalars_le_rational hζ c hc ρ hJ s hs hcoeff hr σ hσ)
  intro a ha
  apply mem_kpTraceCentralScalars.mpr
  apply Global.Arithmetic.LocalGlobalUnitPowers.exists_pow_eq_of_eventually_pow (NeZero.ne n) hζ
  apply Eventually.of_forall
  intro v
  have hv := local_power_of_central_scalar hζ c hc ρ hJ s hs hcoeff v hr σ hσ ha
  obtain ⟨b, hb⟩ := mem_kpTraceCentralScalars.mp hv
  rw [← map_zpow] at hb
  refine ⟨finitePlaceCompletionRingEquiv v b.val, ?_⟩
  rw [← map_pow, ← Units.val_pow_eq_pow_val, hb, Units.coe_map]
  change finitePlaceCompletionRingEquiv v (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion
    ((a ^ ((r : ℤ) - 1 + 2 * r * c) : Kˣ) : K)) = _
  rw [finitePlaceCompletionRingEquiv_toCompletion,
    NumberField.FinitePlace.embedding_apply]
  rfl

include hcoeff in
theorem good_rational_iff_normalize_pow (hgood : KPGoodRegularSupportStatement)
    (hr : 0 < r) (σ : RationalGL K r →* E)
    (hσ : ∀ g, P (σ g) = AdelicGL.rational K r g) (g : GeneralLinear r K)
    (hg : IsRegularElliptic g) :
    IsGoodCoverElement P (σ g) ↔ ∃ x : GeneralLinear r K, x ^ n = kpTraceRationalNormalize c g := by
  rw [good_rational_iff_central_mul_pow hζ c hc ρ hJ s hs hcoeff hgood hr σ hσ g hg,
    kpTraceRationalCentralScalars_eq hζ c hc ρ hJ s hs hcoeff hr σ hσ]
  constructor
  · rintro ⟨a, x, he, _⟩
    obtain ⟨b, hb⟩ := mem_kpTraceCentralScalars.mp a.property
    exact exists_pow_eq_traceDeterminantScalar_inv_mul c g hb he
  · rintro ⟨x, hx⟩
    refine ⟨⟨traceDeterminantScalar c g, mem_kpTraceCentralScalars.mpr
      (traceDeterminantScalar_center_condition c g hx)⟩, x, ?_, ?_⟩
    · rw [hx, kpTraceRationalNormalize, map_inv, mul_inv_cancel_left]
    · rw [hx]
      exact isRegularElliptic_center_mul hg (scalarToCenter (traceDeterminantScalar c g)⁻¹)

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
