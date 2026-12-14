import Langlands.Covering.KazhdanPatterson.KPFiniteCompletionTail
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform
import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement
import Langlands.BaseChange.GeneralLinearSplitWeylDiscriminant
import Langlands.Global.AdelicSiegelDiagonalHeightBound
import Langlands.LocalField.RingEquivTransport

/-! # Cancellation of Weyl discriminant factors on rational elements -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Global Global.AdelicSiegelFactors BaseChange JacquetLanglands IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open GlobalClassFieldTheory.Reciprocity
open scoped Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "G" => GeneralLinear r K

/-- The factor on a rational element at a finite place in the local matching normalization. -/
def kpTraceFiniteWeyl (x : G) (v : FinitePlace K) : ℝ :=
  kpWeylDiscriminantFactor (baseChange K (HeightOneSpectrum.adicAbv K v).Completion r x)

/-- The archimedean factor includes the local multiplicity in the absolute value. -/
def kpTraceInfiniteWeyl (x : G) (v : InfinitePlace K) : ℝ :=
  Real.sqrt (v (weylDiscriminant x) ^ v.mult)

private theorem finite_abs (v : FinitePlace K) (a : K) :
    LocalField.residueNormalizedAbsoluteValue (HeightOneSpectrum.adicAbv K v).Completion
      (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion a) =
        ‖finiteProjection K v (diagonal K a)‖ := by
  let : ValuativeRel (FiniteCompletion K v) := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion K v) := (CompletionPadic.topologicalData v).localField
  have h := LocalField.residueNormalizedAbsoluteValue_map (finitePlaceCompletionRingEquiv v)
    (finitePlaceCompletionContinuousMulEquiv v).continuous
    (finitePlaceCompletionContinuousMulEquiv v).symm.continuous
    (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion a)
  rw [← h, kpFiniteCompletion_residueAbs_eq_norm, finiteProjection_diagonal]
  exact congrArg norm (finitePlaceCompletionRingEquiv_toCompletion v a)

theorem kpTraceFiniteWeyl_eq (x : G) (v : FinitePlace K) :
    kpTraceFiniteWeyl x v = Real.sqrt ‖finiteProjection K v (diagonal K (weylDiscriminant x))‖ := by
  rw [kpTraceFiniteWeyl, kpWeylDiscriminantFactor, weylDiscriminant_baseChange, finite_abs]

omit [NumberField K] in
private theorem weyl_ne {x : G} (hx : IsRegularSemisimple x) : weylDiscriminant x ≠ 0 := by
  have h := det_ordinaryWeylDifferential x hx
  exact h.2 ▸ h.1.ne_zero

/-- The finite places at which the rational Weyl discriminant has nonunit norm. -/
def kpTraceWeylSupport (x : G) (hx : IsRegularSemisimple x) : Finset (FinitePlace K) :=
  (hasFiniteMulSupport_norm_finiteProjection_diagonal K (weyl_ne hx)).toFinset

theorem kpTraceFiniteWeyl_eq_one {x : G} (hx : IsRegularSemisimple x) {v : FinitePlace K}
    (hv : v ∉ kpTraceWeylSupport x hx) : kpTraceFiniteWeyl x v = 1 := by
  rw [kpTraceFiniteWeyl_eq]
  have he : ‖finiteProjection K v (diagonal K (weylDiscriminant x))‖ = 1 := by
    by_contra h
    exact hv (Set.Finite.mem_toFinset _ |>.mpr h)
  rw [he, Real.sqrt_one]

theorem kpTrace_weyl_product {x : G} (hx : IsRegularSemisimple x) (S : Finset (FinitePlace K))
    (hs : kpTraceWeylSupport x hx ⊆ S) :
    (∏ v, kpTraceInfiniteWeyl x v) * (∏ v ∈ S, kpTraceFiniteWeyl x v) = 1 := by
  have h := prod_norm_diagonal_eq_one K (weyl_ne hx)
  have hsub : Function.mulSupport (fun v => ‖finiteProjection K v (diagonal K (weylDiscriminant x))‖) ⊆ S :=
    fun _ hv => hs (Set.Finite.mem_toFinset _ |>.mpr hv)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at h
  have he := congrArg Real.sqrt h
  rw [Real.sqrt_mul (by positivity), Real.sqrt_prod _ (fun _ _ => by positivity),
    Real.sqrt_prod _ (fun _ _ => by positivity), Real.sqrt_one] at he
  simpa only [kpTraceInfiniteWeyl, kpTraceFiniteWeyl_eq, norm_infiniteProjection_diagonal] using he

/-- Multiply local matching identities, with all infinite places and a finite
set containing both discriminant supports. -/
theorem kpTrace_matching_product {x y : G} (hx : IsRegularSemisimple x) (hy : IsRegularSemisimple y)
    (S : Finset (FinitePlace K)) (hs : kpTraceWeylSupport x hx ∪ kpTraceWeylSupport y hy ⊆ S)
    (f g : InfinitePlace K → ℂ) (u w : FinitePlace K → ℂ)
    (hi : ∀ v, (kpTraceInfiniteWeyl x v : ℂ) * f v = (kpTraceInfiniteWeyl y v : ℂ) * g v)
    (hf : ∀ v ∈ S, (kpTraceFiniteWeyl x v : ℂ) * u v = (kpTraceFiniteWeyl y v : ℂ) * w v) :
    (∏ v, f v) * (∏ v ∈ S, u v) = (∏ v, g v) * (∏ v ∈ S, w v) := by
  have h (z : G) (hz : IsRegularSemisimple z) (hsz : kpTraceWeylSupport z hz ⊆ S)
      (a : InfinitePlace K → ℂ) (b : FinitePlace K → ℂ) :
      (∏ v, (kpTraceInfiniteWeyl z v : ℂ) * a v) * (∏ v ∈ S, (kpTraceFiniteWeyl z v : ℂ) * b v) =
        (∏ v, a v) * (∏ v ∈ S, b v) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_mul_mul_comm,
      ← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
      kpTrace_weyl_product hz S hsz, Complex.ofReal_one, one_mul]
  rw [← h x hx (Finset.union_subset_iff.mp hs).1 f u, ← h y hy (Finset.union_subset_iff.mp hs).2 g w]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ => hi v) (Finset.prod_congr rfl hf)

end Langlands.KazhdanPatterson
