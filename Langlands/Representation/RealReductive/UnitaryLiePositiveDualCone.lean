import Langlands.Representation.RealReductive.UnitaryLiePositiveCone

/-!
# Positive dual functionals and compact trace sublevels
-/

open Langlands.Shimura Matrix Set
open scoped Classical ComplexOrder Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Dual" => A →L[ℝ] ℝ

/-- Linear functionals bounded below on the positive cone by a positive multiple
of the ambient norm. -/
def unitaryLiePositiveDualCone (p : ι → ℕ) : Set Dual :=
  {ℓ | ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ unitaryLiePositiveCone p, ε * ‖X‖ ≤ ℓ X}

omit [Fintype ι] in
private theorem smul_mem_unitaryLiePositiveCone {X : A} (hX : X ∈ unitaryLiePositiveCone p)
    {t : ℝ} (ht : 0 ≤ t) : t • X ∈ unitaryLiePositiveCone p := by
  intro i
  change ((-Complex.I) • (signatureMatrix n (p i) * (t • X i))).PosSemidef
  rw [Matrix.mul_smul, smul_comm]
  exact (hX i).smul ht

private theorem inv_norm_smul_mem_positiveCone_unitSphere {X : A}
    (hX : X ∈ unitaryLiePositiveCone p) (hne : X ≠ 0) :
    ‖X‖⁻¹ • X ∈ unitaryLiePositiveCone p ∩ Metric.sphere (0 : A) 1 := by
  refine ⟨smul_mem_unitaryLiePositiveCone hX (by positivity), ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

theorem exists_unitaryLiePositiveDualCone_uniform (ℓ : Dual)
    (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) :
    ∃ (U : Set Dual) (ε : ℝ), IsOpen U ∧ ℓ ∈ U ∧ 0 < ε ∧
      ∀ k ∈ U, ∀ X ∈ unitaryLiePositiveCone p, ε * ‖X‖ ≤ k X := by
  obtain ⟨c, hc, hbound⟩ := hℓ
  let K := unitaryLiePositiveCone p ∩ Metric.sphere (0 : A) 1
  have hK : IsCompact K :=
    (isCompact_sphere _ _).inter_left (isClosed_unitaryLiePositiveCone p)
  let V := {q : Dual × A | c / 2 < q.1 q.2}
  have hV : IsOpen V := isOpen_lt continuous_const (continuous_fst.clm_apply continuous_snd)
  have hsub : {ℓ} ×ˢ K ⊆ V := by
    rintro ⟨k, X⟩ ⟨hk, hX⟩
    have hn : ‖X‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hX.2
    have hl := hbound X hX.1
    rw [hn, mul_one] at hl
    have he : k = ℓ := hk
    subst k
    exact (half_lt_self hc).trans_le hl
  obtain ⟨U, W, hU, _, hℓU, hKW, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hV hsub
  refine ⟨U, c / 2, hU, hℓU (by simp), by positivity, fun k hk X hX => ?_⟩
  by_cases h : X = 0
  · simp [h]
  · have hv := inv_norm_smul_mem_positiveCone_unitSphere hX h
    have hp : (k, ‖X‖⁻¹ • X) ∈ U ×ˢ W := ⟨hk, hKW hv⟩
    have hlt : c / 2 < k (‖X‖⁻¹ • X) := hUW hp
    rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ (norm_pos_iff.mpr h)] at hlt
    exact hlt.le

theorem isOpen_unitaryLiePositiveDualCone (p : ι → ℕ) :
    IsOpen (unitaryLiePositiveDualCone (n := n) p) := by
  refine isOpen_iff_mem_nhds.mpr fun ℓ hℓ => ?_
  obtain ⟨U, ε, hU, hℓU, hε, h⟩ := exists_unitaryLiePositiveDualCone_uniform ℓ hℓ
  exact Filter.mem_of_superset (hU.mem_nhds hℓU) fun k hk => ⟨ε, hε, h k hk⟩

theorem isCompact_unitaryLiePositiveCone_sublevel {ℓ : Dual}
    (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) (R : ℝ) :
    IsCompact (unitaryLiePositiveCone p ∩ {X : A | ℓ X ≤ R}) := by
  obtain ⟨ε, hε, hbound⟩ := hℓ
  have hclosed := (isClosed_unitaryLiePositiveCone (n := n) p).inter
    (isClosed_le ℓ.continuous continuous_const (g := fun _ => R))
  apply (isCompact_closedBall (0 : A) (R / ε)).of_isClosed_subset hclosed
  rintro X ⟨hX, hR⟩
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hε, mul_comm]
  exact (hbound X hX).trans hR

private def unitaryLieHermitianCoordinateLinear (p : ι → ℕ) (i : ι) : A →ₗ[ℝ] Mat :=
  (-Complex.I) • ((LinearMap.mulLeft ℝ (signatureMatrix n (p i))).comp (LinearMap.proj i))

/-- The sum of the real traces of the Hermitian coordinates. -/
def unitaryLieConeTrace (p : ι → ℕ) : Dual :=
  (∑ i, Complex.reCLM.toLinearMap.comp
    ((Matrix.traceLinearMap (Fin n) ℝ ℂ).comp (unitaryLieHermitianCoordinateLinear p i)))
      |>.toContinuousLinearMap

theorem unitaryLieConeTrace_apply (p : ι → ℕ) (X : A) :
    unitaryLieConeTrace p X = ∑ i, (trace (unitaryLieHermitianCoordinate p X i)).re := by
  change (∑ i, Complex.reCLM.toLinearMap.comp
    ((Matrix.traceLinearMap (Fin n) ℝ ℂ).comp (unitaryLieHermitianCoordinateLinear p i))) X = _
  rw [LinearMap.sum_apply]
  rfl

omit [Fintype ι] in
private theorem unitaryLieHermitianCoordinate_eq_zero {X : A} (i : ι)
    (h : unitaryLieHermitianCoordinate p X i = 0) : X i = 0 := by
  let J := signatureMatrix n (p i)
  change (-Complex.I) • (J * X i) = 0 at h
  have hzero := (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hJ : J * J = 1 := signatureMatrix_sq n (p i)
  simpa only [← mul_assoc, hJ, one_mul, mul_zero] using congrArg (J * ·) hzero

theorem unitaryLieConeTrace_pos {X : A} (hX : X ∈ unitaryLiePositiveCone p) (hne : X ≠ 0) :
    0 < unitaryLieConeTrace p X := by
  have hnonneg (i : ι) : 0 ≤ (trace (unitaryLieHermitianCoordinate p X i)).re :=
    (Complex.nonneg_iff.mp (hX i).trace_nonneg).1
  obtain ⟨i, hi⟩ : ∃ i, X i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have htrace : trace (unitaryLieHermitianCoordinate p X i) ≠ 0 := by
    intro hz
    exact hi (unitaryLieHermitianCoordinate_eq_zero i ((hX i).trace_eq_zero_iff.mp hz))
  have hre : 0 < (trace (unitaryLieHermitianCoordinate p X i)).re := by
    refine lt_of_le_of_ne (hnonneg i) fun h => htrace ?_
    exact Complex.ext h.symm ((Complex.nonneg_iff.mp (hX i).trace_nonneg).2).symm
  rw [unitaryLieConeTrace_apply]
  exact Finset.sum_pos' (fun j _ => hnonneg j) ⟨i, Finset.mem_univ _, hre⟩

/-- The Hermitian trace has a uniform positive lower bound on the intersection
of the positive cone with the ambient unit sphere. -/
theorem unitaryLieConeTrace_mem_positiveDualCone (p : ι → ℕ) :
    unitaryLieConeTrace (n := n) p ∈ unitaryLiePositiveDualCone p := by
  let C := unitaryLiePositiveCone (n := n) p
  let K := C ∩ Metric.sphere (0 : A) 1
  let ℓ := unitaryLieConeTrace (n := n) p
  have hK : IsCompact K :=
    (isCompact_sphere _ _).inter_left (isClosed_unitaryLiePositiveCone p)
  by_cases hk : K.Nonempty
  · obtain ⟨Y, hY, hmin⟩ := hK.exists_isMinOn hk ℓ.continuous.continuousOn
    have hYn : Y ≠ 0 := by
      intro he
      have h := hY.2
      simp [he] at h
    refine ⟨ℓ Y, unitaryLieConeTrace_pos hY.1 hYn, fun X hX => ?_⟩
    by_cases h : X = 0
    · simp [h]
    · have hle : ℓ Y ≤ ℓ (‖X‖⁻¹ • X) := hmin (inv_norm_smul_mem_positiveCone_unitSphere hX h)
      rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.mpr h)] at hle
      exact hle
  · refine ⟨1, one_pos, fun X hX => ?_⟩
    have h : X = 0 := by
      by_contra hne
      exact hk ⟨_, inv_norm_smul_mem_positiveCone_unitSphere hX hne⟩
    simp [h]

end

end Langlands.RealReductive
