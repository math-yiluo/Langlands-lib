import Langlands.Covering.KazhdanPatterson.KPMatchedLiftTrace
import Langlands.Covering.KazhdanPatterson.KPTraceWeylProduct
import Langlands.Covering.KazhdanPatterson.KPRankTwoUnramifiedPlaceEquivariance

/-! # Product formula for the trace transfer scalar -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Global Global.AdelicSiegelFactors BaseChange JacquetLanglands IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open GlobalClassFieldTheory.Reciprocity
open scoped Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open scoped NNReal
variable {r n : ℕ} [NeZero n] {c : ℤ}

/-- The arithmetic part of the transfer scalar is the square root of the
power Jacobian under the first Mezo assumption. -/
theorem kpMatchedTraceScale_eq (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (hr : 1 < r) (h : KPMezoAssumptionOne n r c)
    (s : ℝ≥0) :
    kpMatchedTraceScale F r n c s =
      (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (n : F)) : ℂ) ^ r * (s : ℂ) := by
  let a := LocalField.residueNormalizedAbsoluteValue F (n : F)
  have ha : 0 < a := (LocalField.residueNormalizedAbsoluteValue F).pos (by exact_mod_cast NeZero.ne n)
  have hc : kpCharacterLiftConstant F r n c = Real.sqrt a ^ r := by
    have hd : kpCenterDegree r n c = 1 := by
      rw [kpCenterDegree, show (r : ℤ) - 1 + 2 * r * c = (r : ℤ) * (1 + 2 * c) - 1 by ring]
      exact (h r hr le_rfl).2
    rw [kpCharacterLiftConstant, hd, show kpLocalDegreeFactor F 1 = 1 by simp [kpLocalDegreeFactor],
      one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ha.le,
      show (1 / 2 : ℝ) * r = r / 2 by ring]
  have hu : (Real.sqrt a : ℂ) ^ r ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr ha).ne')
  rw [kpMatchedTraceScale, hc, Complex.ofReal_pow]
  congr 1
  apply mul_left_cancel₀ hu
  rw [mul_inv_cancel_left₀ hu]
  rw [← mul_pow, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt ha.le]

variable {K : Type} [Field K] [NumberField K]
set_option quotPrecheck false
local notation "Fv" => fun v : FinitePlace K => (HeightOneSpectrum.adicAbv K v).Completion

/-- The archimedean factor of the square root of the torus power Jacobian. -/
def kpInfinitePowerScale (K : Type) [Field K] [NumberField K] (r n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) ^ Module.finrank ℚ K) ^ r

theorem kpFinitePlace_residueAbs_natCast (v : FinitePlace K) (m : ℕ) :
    LocalField.residueNormalizedAbsoluteValue (Fv v) (m : Fv v) =
        ‖finiteProjection K v (diagonal K (m : K))‖ := by
  let : ValuativeRel (FiniteCompletion K v) := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion K v) := (CompletionPadic.topologicalData v).localField
  have h := LocalField.residueNormalizedAbsoluteValue_map (finitePlaceCompletionRingEquiv v)
    (finitePlaceCompletionContinuousMulEquiv v).continuous
    (finitePlaceCompletionContinuousMulEquiv v).symm.continuous
    (m : Fv v)
  rw [← h, kpFiniteCompletion_residueAbs_eq_norm, finiteProjection_diagonal, ← map_natCast (algebraMap K (Fv v)) m]
  exact congrArg norm (finitePlaceCompletionRingEquiv_toCompletion v (m : K))

/-- For any finite set containing the wild places, only the ratios of the
local Haar measures remain after multiplication by the infinite factor. -/
theorem kpMatchedTraceScale_product (hr : 1 < r) (h : KPMezoAssumptionOne n r c)
    (V : Finset (FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n) (s : V → ℝ≥0) :
    (kpInfinitePowerScale K r n : ℂ) * ∏ v : V, kpMatchedTraceScale (Fv v.val) r n c (s v) =
      ∏ v : V, (s v : ℂ) := by
  have hp := prod_norm_diagonal_eq_one K (show (n : K) ≠ 0 by exact_mod_cast NeZero.ne n)
  have hs : Function.mulSupport (fun v => ‖finiteProjection K v (diagonal K (n : K))‖) ⊆ V := by
    intro v hmem
    by_contra hn
    exact hmem ((kpFinitePlace_residueAbs_natCast v n).symm.trans
      (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v (hv ⟨v, hn⟩)))
  rw [finprod_eq_prod_of_mulSupport_subset _ hs] at hp
  simp only [norm_infiniteProjection_diagonal, NumberField.InfinitePlace.map_natCast,
    ← Finset.prod_attach V, Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq] at hp
  have he := congrArg Real.sqrt hp
  rw [Real.sqrt_mul (by positivity), Real.sqrt_prod _ (fun _ _ => by positivity), Real.sqrt_one] at he
  have hl (v : V) : kpMatchedTraceScale (Fv v.val) r n c (s v) =
      (Real.sqrt ‖finiteProjection K v.val (diagonal K (n : K))‖ : ℂ) ^ r * (s v : ℂ) := by
    have : CharZero (Fv v.val) := charZero_of_injective_algebraMap (algebraMap K _).injective
    rw [kpMatchedTraceScale_eq _ hr h, kpFinitePlace_residueAbs_natCast]
  rw [show V.attach = (Finset.univ : Finset V) by ext; simp] at he
  simp_rw [hl]
  rw [Finset.prod_mul_distrib, ← mul_assoc, kpInfinitePowerScale, Finset.prod_pow,
    ← Complex.ofReal_prod, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_pow, he, one_pow,
    Complex.ofReal_one, one_mul]

end Langlands.KazhdanPatterson
