import Langlands.Covering.KazhdanPatterson.KPTraceGoodDescent
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport

/-! # Good powers and adelic centralizers -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open Langlands.Global NumberField KTheory JacquetLanglands BaseChange
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

section General

variable {K : Type*} [Field K] [NumberField K] {r n : ℕ} {E : Type*} [Group E]

/-- Rational scalars whose images under the given splitting lie in the full center. -/
def kpTraceRationalCentralScalars (σ : RationalGL K r →* E) : Subgroup Kˣ :=
  (Subgroup.center E).comap (σ.comp scalar)

/-- Passing to a regular power of a rational matrix preserves its adelic centralizer. -/
theorem commute_rational_pow_iff {x : GeneralLinear r K} (hx : IsRegularSemisimple (x ^ n))
    (g : AdelicGL K r) :
    Commute g (AdelicGL.rational K r x ^ n) ↔ Commute g (AdelicGL.rational K r x) := by
  refine ⟨fun h => ?_, fun h => h.pow_right n⟩
  apply kpAdelicGL_ext
  intro v
  have hv := h.map (kpAdelicGLEval r v)
  rw [map_pow, kpAdelicGLEval_rational] at hv
  rw [map_mul, map_mul, kpAdelicGLEval_rational]
  let f := Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K v)) (n := Fin r)
  have hr : IsRegularSemisimple (f x ^ n) := by
    rw [← map_pow]
    change ((x ^ n).val.map (algebraMap K (placeCompletion K v))).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact (show (x ^ n).val.charpoly.Separable from hx).map
  have hc : kpAdelicGLEval r v g ∈ glCentralizer (f x ^ n) := by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact hv
  rw [glCentralizer_pow_of_regular hr, glCentralizer_eq_centralizer,
    Subgroup.mem_centralizer_singleton_iff] at hc
  exact hc

theorem good_central_mul_rational_pow (p : E →* AdelicGL K r)
    (hc : p.ker ≤ Subgroup.center E) (hk : ∀ z ∈ p.ker, z ^ n = 1)
    {x : GeneralLinear r K} (hx : IsRegularSemisimple (x ^ n))
    {u z : E} (hu : p u = AdelicGL.rational K r x) (hz : z ∈ Subgroup.center E) :
    IsGoodCoverElement p (z * u ^ n) := by
  intro y hy
  have hyz : Commute y z := Subgroup.mem_center_iff.mp hz y
  apply hyz.mul_right
  have he := hy.eq
  rw [map_mul, map_pow, ← mul_assoc, (hyz.map p).eq, mul_assoc, mul_assoc,
    mul_left_cancel_iff, hu] at he
  have hm : ⁅u, y⁆ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute, hu]
    exact ((commute_rational_pow_iff hx _).mp he).symm
  exact (pow_mul_eq_mul_pow_of_commutator_mem_center n (hc hm) (hk _ hm)).symm

end General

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

include hcoeff in
theorem kpTraceCentralScalars_le_rational (hr : 0 < r) (σ : RationalGL K r →* E)
    (hσ : ∀ g, P (σ g) = AdelicGL.rational K r g) :
    kpTraceCentralScalars Kˣ n r c ≤ kpTraceRationalCentralScalars σ := by
  intro a ha
  exact rationalScalarLift_mem_center_of_power hζ c hc ρ hJ s hs hcoeff hr σ hσ ha

include hcoeff in
/-- The good regular elliptic classes are exactly the rational central multiples
of regular elliptic powers, assuming the local good regular support theorem. -/
theorem good_rational_iff_central_mul_pow (hgood : KPGoodRegularSupportStatement)
    (hr : 0 < r) (σ : RationalGL K r →* E)
    (hσ : ∀ g, P (σ g) = AdelicGL.rational K r g) (g : GeneralLinear r K)
    (hg : IsRegularElliptic g) :
    IsGoodCoverElement P (σ g) ↔ ∃ (a : kpTraceRationalCentralScalars σ) (x : GeneralLinear r K),
      g = scalar a.val * x ^ n ∧ IsRegularElliptic (x ^ n) := by
  constructor
  · intro hγ
    obtain ⟨a, x, ha, _, he, hx⟩ :=
      exists_rational_central_mul_pow_of_good hζ c hc ρ hJ s hs hcoeff hgood hr σ hσ g hg hγ
    exact ⟨⟨a, ha⟩, x, he, hx⟩
  · rintro ⟨a, x, he, hx⟩
    rw [he, map_mul, map_pow]
    have hA (z : rootsOfUnity n K) : z ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (z : Kˣ)).mp z.property)
    exact good_central_mul_rational_pow P (kpNumberFieldAdelicProjection_ker_le_center D₀)
      (kpNumberFieldAdelicProjection_ker_pow D₀ hA) hx.1 (hσ x) a.property

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
