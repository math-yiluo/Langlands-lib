import Langlands.Covering.KazhdanPatterson.KPFittingDiscriminant
import Langlands.Covering.KazhdanPatterson.KPParabolicTransfer

/-! # The adjoint discriminant under the local power shift -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory _root_.Topology HarmonicAnalysis UnitConjugation Module Filter
open HarmonicAnalysis.LinearHaarScaling.Internal (absE absE_units)
open scoped ENNReal

variable (F : Type*) [Field F] {A : Type*} [Ring A] [Algebra F A]

/-- The divided difference of the power polynomial at left and right
multiplication by `1 + X`. -/
def kpPowerDifference (n : ℕ) (X : A) : Module.End F A :=
  ∑ i ∈ Finset.range n, LinearMap.mulLeft F (1 + X) ^ i *
    LinearMap.mulRight F (1 + X) ^ (n - 1 - i)

theorem kpPowerDifference_ad (n : ℕ) (X : A) :
    kpPowerDifference F n X * adjointEndomorphism F X =
      adjointEndomorphism F ((1 + X) ^ n - 1) ∧
    Commute (kpPowerDifference F n X) (adjointEndomorphism F X) := by
  have h := LinearMap.commute_mulLeft_right (R := F) (1 + X) (1 + X)
  have he : adjointEndomorphism F X =
      LinearMap.mulLeft F (1 + X) - LinearMap.mulRight F (1 + X) := by
    ext y
    simp [add_mul, mul_add]
  have hp : adjointEndomorphism F ((1 + X) ^ n - 1) =
      LinearMap.mulLeft F (1 + X) ^ n - LinearMap.mulRight F (1 + X) ^ n := by
    rw [LinearMap.pow_mulLeft, LinearMap.pow_mulRight]
    ext y
    simp [sub_mul, mul_sub]
  rw [he, hp]
  exact ⟨h.geom_sum₂_mul n, (h.geom_sum₂_mul n).trans (h.mul_geom_sum₂ n).symm⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem isometricAbsDet {V : Type*} [NormedAddCommGroup V] [Module F V]
    [FiniteDimensional F V] [IsModuleTopology F V] [ProperSpace V] (D : Module.End F V)
    (hD : ∀ x, ‖D x‖ = ‖x‖) : absE D.det = 1 := by
  have hi : Function.Injective D := by
    intro x y he
    apply sub_eq_zero.mp
    rw [← norm_eq_zero, ← hD, map_sub, he, sub_self, norm_zero]
  let E := LinearEquiv.ofBijective D ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := Measure.addHaar
  have : μ.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure V).IsAddHaarMeasure
  let B := Metric.ball (0 : V) 1
  have hB : IsOpen B := Metric.isOpen_ball
  have hp : E ⁻¹' B = B := by
    ext x
    change D x ∈ Metric.ball (0 : V) 1 ↔ x ∈ Metric.ball (0 : V) 1
    simp [Metric.mem_ball, hD]
  have hμ : μ B ≠ 0 := (hB.measure_pos μ ⟨0, Metric.mem_ball_self one_pos⟩).ne'
  have hfin : μ B ≠ ∞ := measure_ball_lt_top.ne
  have hm := congrArg (fun ν : Measure V => ν B) (map_linearEquiv_addHaar μ E)
  change μ.map E B = _ at hm
  have hE : Continuous E := IsModuleTopology.continuous_of_linearMap E.toLinearMap
  rw [Measure.map_apply hE.measurable hB.measurableSet, hp] at hm
  change μ B = ↑((distribHaarChar F (LinearEquiv.det E))⁻¹) * μ B at hm
  change absE (E.toLinearMap.det) = 1
  rw [← LinearEquiv.coe_det, absE_units, ← ENNReal.coe_one, ENNReal.coe_inj,
    ← inv_eq_one, ← ENNReal.coe_inj, ENNReal.coe_one]
  exact (ENNReal.mul_left_inj hμ hfin).mp (hm.symm.trans (one_mul _).symm)

private theorem powerDifferenceIsometry (K : Type*) [NontriviallyNormedField K]
    (B : Type*) [NormedRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    (n : ℕ) (hn : (n : K) ≠ 0) :
    ∀ᶠ X : B in 𝓝 0, ∀ y : B, ‖(n : K)⁻¹ • kpPowerDifference K n X y‖ = ‖y‖ := by
  let L := ContinuousLinearMap.mul K B
  let R := L.flip
  let D (X : B) : B →L[K] B :=
    ∑ i ∈ Finset.range n, L (1 + X) ^ i * R (1 + X) ^ (n - 1 - i)
  have he (X : B) : ContinuousLinearMap.toLinearMapRingHom (D X) = kpPowerDifference K n X := by
    simp only [D, map_sum, map_mul, map_pow, kpPowerDifference]
    rfl
  have hc : Continuous D := by
    unfold D
    fun_prop
  have hL : L 1 = 1 := by ext x; change 1 * x = x; rw [one_mul]
  have hR : R 1 = 1 := by ext x; change x * 1 = x; rw [mul_one]
  let U (X : B) := (n : K)⁻¹ • D X - 1
  have hu : U 0 = 0 := by
    have hd : D 0 = (n : K) • (1 : B →L[K] B) := by
      rw [Nat.cast_smul_eq_nsmul]
      simp [D, hL, hR]
    unfold U
    rw [hd, inv_smul_smul₀ hn, sub_self]
  have hsmall : ∀ᶠ X in 𝓝 (0 : B), ‖U X‖ < 1 := by
    have : Continuous U := by unfold U; fun_prop
    exact (this.norm.continuousAt.eventually (gt_mem_nhds (by simp [hu])))
  filter_upwards [hsmall] with X hX y
  by_cases hy : y = 0
  · simp [hy]
  rw [← he]
  have hs : ‖U X y‖ < ‖y‖ := (ContinuousLinearMap.le_opNorm _ _).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr hy) hX)
  have heq : ‖(n : K)⁻¹ • D X y‖ = ‖-y‖ := by
    apply IsUltrametricDist.norm_eq_of_add_norm_lt_max
    rw [norm_neg, ← sub_eq_add_neg]
    exact hs.trans_le (le_max_right _ _)
  exact heq.trans (norm_neg _)

variable [FiniteDimensional F A] [TopologicalSpace A] [IsModuleTopology F A]

/-- Near zero the divided difference is invertible. Every stable subspace
has the same determinant modulus as for scalar multiplication by `n`. -/
theorem kpPowerDifference_det (n : ℕ) (hn : (n : F) ≠ 0) :
    ∀ᶠ X : A in 𝓝 0, Function.Injective (kpPowerDifference F n X) ∧
      ∀ (Q : Submodule F A) (hQ : ∀ x ∈ Q, kpPowerDifference F n X x ∈ Q),
        absE ((kpPowerDifference F n X).restrict hQ).det = absE (n : F) ^ finrank F Q := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  have : IsUltrametricDist A := BaseChange.finiteAlgebraNormedRing_ultrametric F A
  filter_upwards [powerDifferenceIsometry F A n hn] with X hX
  constructor
  · intro x y he
    apply sub_eq_zero.mp
    rw [← norm_eq_zero, ← hX, map_sub, he, sub_self, smul_zero, norm_zero]
  intro Q hQ
  have : IsModuleTopology F Q := UnitConjugation.isModuleTopology_submodule Q
  have : ProperSpace Q := FiniteDimensional.proper F Q
  let T := (kpPowerDifference F n X).restrict hQ
  have hu : absE ((n : F)⁻¹ • T).det = 1 :=
    isometricAbsDet F _ (fun y => hX y.val)
  calc
    absE T.det = absE ((n : F) • ((n : F)⁻¹ • T)).det := by rw [smul_inv_smul₀ hn]
    _ = absE ((n : F) ^ finrank F Q) * absE ((n : F)⁻¹ • T).det := by
      rw [LinearMap.det_smul]; simp [absE]
    _ = _ := by rw [hu, mul_one]; simp [absE]

/-- The factor on the square root of the modulus of the adjoint coefficient. -/
def kpPowerShiftScale (A : Type*) [Ring A] [Algebra F A] [FiniteDimensional F A] (n : ℕ) : ℝ :=
  Real.sqrt ((absE (n : F)).toReal ^ (finrank F A - lieAlgebraRank F A))

/-- On a neighborhood of zero the power shift preserves regularity and
multiplies the normalized discriminant by a constant on the regular set. -/
theorem kpPowerShiftDelta (n : ℕ) (hn : (n : F) ≠ 0) :
    ∀ᶠ X : A in 𝓝 0, X ∈ regularSet F A →
      (1 + X) ^ n - 1 ∈ regularSet F A ∧
      kpLieDelta F ((1 + X) ^ n - 1) = kpPowerShiftScale F A n * kpLieDelta F X := by
  filter_upwards [kpPowerDifference_det F n hn] with X hD hx
  obtain ⟨he, hc⟩ := kpPowerDifference_ad F n X
  obtain ⟨hd, Q, hQ, hdim, hcoeff⟩ := kpFittingDiscriminant _ _ hc hD.1
  rw [he] at hd hcoeff
  have ht := (mem_regularSet_iff F X).mp hx
  refine ⟨(mem_regularSet_iff F _).mpr (hd.trans ht), ?_⟩
  rw [kpMovingDimension, ht] at hdim
  rw [_root_.Polynomial.trailingCoeff, _root_.Polynomial.trailingCoeff, hd, ht] at hcoeff
  unfold kpLieDelta adjointEta kpPowerShiftScale
  rw [hcoeff, show ∀ a b : F, absE (a * b) = absE a * absE b from by intros; simp [absE],
    hD.2 Q hQ, hdim, ENNReal.toReal_mul, ENNReal.toReal_pow, Real.sqrt_mul (by positivity)]

end Langlands.KazhdanPatterson
