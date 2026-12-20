import Langlands.Covering.KazhdanPatterson.KPTraceRealFrames
import Langlands.Covering.KazhdanPatterson.KPArchAbelPowers

/-! # A radial pair for the real square comparison -/

noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix Langlands.Archimedean _root_.Topology
open scoped Matrix.Norms.Operator CompactlySupported ContDiff

variable {m : ℕ}
local notation "G" => (Langlands.GeneralLinear m ℝ)
local notation "GC" => (Langlands.GeneralLinear m ℂ)
local notation "K" => (unitaryCompact ℝ m)
local notation "M" => (Matrix (Fin m) (Fin m) ℝ)
local notation "MC" => (Matrix (Fin m) (Fin m) ℂ)
local notation "ι" => Complex.ofRealHom

/-- Complexification of a real invertible matrix. -/
def complexifyRealGL : G →* GC := Units.map (ι).mapMatrix.toMonoidHom

theorem isClosedEmbedding_complexifyRealGL : IsClosedEmbedding (complexifyRealGL (m := m)) := by
  have h : IsClosedEmbedding (fun T : M => T.map ι) := Complex.isometry_ofReal.isClosedEmbedding.matrix_map
  have h' : IsClosedEmbedding ⇑((ι).mapMatrix.toMonoidHom) := h
  exact h'.units_map

private theorem unitary_of_real {R : M} (h : Rᵀ * R = 1) : R.map ι ∈ unitaryGroup (Fin m) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have ht : (R.map ι)ᴴ = Rᵀ.map ι :=
    (Matrix.conjTranspose_map _ fun x => (Complex.conj_ofReal x).symm).symm
  rw [ht, ← Matrix.map_mul, mul_eq_one_comm.mp h]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem complexifyRealGL_mem_unitary (k : K) : complexifyRealGL k.val ∈ unitaryCompact ℂ m :=
  unitary_of_real ((mem_orthogonalGroup_iff' _ _).mp k.property)

theorem RealSingularFrames.complexify {T L R : M} {u : Fin m → ℝ}
    (h : RealSingularFrames T u L R) : HasSingularSquares (T.map ι) (u ^ 2) := by
  refine ⟨⟨R.map ι, unitary_of_real h.right⟩, ?_⟩
  have hr : (R.map ι)ᴴ = Rᵀ.map ι :=
    (Matrix.conjTranspose_map _ fun x => (Complex.conj_ofReal x).symm).symm
  have ht : (T.map ι)ᵀᴴ = T.map ι := by ext i j; simp
  have he : Tᵀ * T = R * diagonal (u ^ 2) * Rᵀ := by
    calc
      Tᵀ * T = Tᵀ * (L * diagonal u * Rᵀ) := congrArg (Tᵀ * ·) h.eq
      _ = R * diagonal (u ^ 2) * Rᵀ := by
        rw [← mul_assoc, ← mul_assoc, h.transpose_mul, mul_assoc R, diagonal_mul_diagonal]
        rw [sq]; rfl
  change rowGram (T.map ι) = R.map ι * _ * (R.map ι)ᴴ
  rw [rowGram, ht, hr, ← Matrix.transpose_map, ← Matrix.map_mul, he, Matrix.map_mul, Matrix.map_mul]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Square root of the normalized radial weight times the degree-two cutoff. -/
def realSourceMatrix (c : ℝ) (T : MC) : ℂ :=
  Real.sqrt (normalizedWeight 2 T) • radialCutoff 2 c T

theorem contDiff_realSourceMatrix (c : ℝ) : ContDiff ℝ ∞ (realSourceMatrix (m := m) c) := by
  rw [contDiff_iff_contDiffAt]
  intro T
  by_cases ht : IsUnit T
  · have he : ∀ i j : Fin m, ContDiffAt ℝ ∞ (fun Y : MC => Y i j) T := fun i j =>
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt
    exact ((contDiffAt_normalizedWeight (n := 2) (by decide) he ht).sqrt
      (normalizedWeight_pos (by decide) ht).ne').smul (contDiff_radialCutoff m (by decide) c).contDiffAt
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [radialCutoff_eventually_zero (n := 2) (by decide) c ht] with Y hy
    rw [realSourceMatrix, hy, smul_zero]

variable (m)

/-- The real linear test before squaring singular values. -/
def realSource (c : ℝ) : C_c(G, ℂ) where
  toFun g := realSourceMatrix c (complexifyRealGL g).val
  continuous_toFun := (contDiff_realSourceMatrix c).continuous.comp
    (Units.continuous_val.comp isClosedEmbedding_complexifyRealGL.continuous)
  hasCompactSupport' := HasCompactSupport.smul_left
    (f := fun g : G => Real.sqrt (normalizedWeight 2 (complexifyRealGL g).val))
    ((hasCompactSupport_radialCutoff_group m (n := 2) (by decide) c).comp_isClosedEmbedding
      isClosedEmbedding_complexifyRealGL)

/-- The radial function for the real spin test after squaring singular values. -/
def realTarget (c : ℝ) : C_c(G, ℂ) where
  toFun g := radialTarget m c (complexifyRealGL g)
  continuous_toFun := (radialTarget m c).continuous.comp isClosedEmbedding_complexifyRealGL.continuous
  hasCompactSupport' := (radialTarget m c).hasCompactSupport.comp_isClosedEmbedding
    isClosedEmbedding_complexifyRealGL

variable {m}

private theorem source_mul (c : ℝ) (g : GC) (L R : unitaryGroup (Fin m) ℂ) :
    realSourceMatrix c (L.val * g.val * R.val) = realSourceMatrix c g.val := by
  rw [realSourceMatrix, realSourceMatrix, normalizedWeight_mul_unitary (by decide) g.isUnit,
    radialCutoff_mul_unitary 2 c g.isUnit]

theorem realSource_left (c : ℝ) (k : K) (g : G) :
    realSource m c (k.val * g) = realSource m c g := by
  change realSourceMatrix c (complexifyRealGL _).val = realSourceMatrix c (complexifyRealGL g).val
  rw [map_mul, Units.val_mul]
  simpa only [Submonoid.coe_one, mul_one] using source_mul c (complexifyRealGL g)
    ⟨(complexifyRealGL k.val).val, complexifyRealGL_mem_unitary k⟩ 1

theorem realSource_right (c : ℝ) (k : K) (g : G) :
    realSource m c (g * k.val) = realSource m c g := by
  change realSourceMatrix c (complexifyRealGL _).val = realSourceMatrix c (complexifyRealGL g).val
  rw [map_mul, Units.val_mul]
  simpa only [Submonoid.coe_one, one_mul] using source_mul c (complexifyRealGL g) 1
    ⟨(complexifyRealGL k.val).val, complexifyRealGL_mem_unitary k⟩

theorem realTarget_left (c : ℝ) (k : K) (g : G) :
    realTarget m c (k.val * g) = realTarget m c g := by
  change radialTarget m c (complexifyRealGL _) = radialTarget m c (complexifyRealGL g)
  rw [map_mul]
  exact (biUnitary_radialTarget m c).2 _ ⟨_, complexifyRealGL_mem_unitary k⟩

theorem realTarget_right (c : ℝ) (k : K) (g : G) :
    realTarget m c (g * k.val) = realTarget m c g := by
  change radialTarget m c (complexifyRealGL _) = radialTarget m c (complexifyRealGL g)
  rw [map_mul]
  exact (biUnitary_radialTarget m c).1 _ ⟨_, complexifyRealGL_mem_unitary k⟩

theorem realSource_inv (c : ℝ) (g : G) : realSource m c g⁻¹ = realSource m c g := by
  change realSourceMatrix c (complexifyRealGL g⁻¹).val = realSourceMatrix c (complexifyRealGL g).val
  rw [map_inv, GeneralLinearGroup.coe_inv, realSourceMatrix, realSourceMatrix,
    normalizedWeight_inv (by decide) (complexifyRealGL g).isUnit,
    radialCutoff_inv 2 c (complexifyRealGL g).isUnit]

theorem realTarget_inv (c : ℝ) (g : G) : realTarget m c g⁻¹ = realTarget m c g := by
  change radialCutoff 1 c (complexifyRealGL g⁻¹).val = radialCutoff 1 c (complexifyRealGL g).val
  rw [map_inv, GeneralLinearGroup.coe_inv, radialCutoff_inv 1 c (complexifyRealGL g).isUnit]

theorem realSource_nonneg (c : ℝ) (g : G) :
    0 ≤ (realSource m c g).re ∧ (realSource m c g).im = 0 := by
  obtain ⟨hr,hi⟩ := radialCutoff_nonneg 2 c (complexifyRealGL g).isUnit
  simpa [realSource, realSourceMatrix, Complex.real_smul, hi] using
    mul_nonneg (Real.sqrt_nonneg (normalizedWeight 2 (complexifyRealGL g).val)) hr

theorem realSource_pos {c : ℝ} (g : G) (hc : radialHeight 2 (complexifyRealGL g).val < c) :
    0 < (realSource m c g).re := by
  simpa [realSource, realSourceMatrix, Complex.real_smul] using
    mul_pos (Real.sqrt_pos.mpr (normalizedWeight_pos (n := 2) (by decide) (complexifyRealGL g).isUnit))
      (radialCutoff_pos 2 (complexifyRealGL g).isUnit hc)

/-- The determinant on the source accounts for the difference between the normalized
weight and the weight for integration in the strict upper entries. -/
theorem realRadialPair_eq (c : ℝ) {g h : G} {u : Fin m → ℝ} {L R L' R' : M}
    (hg : RealSingularFrames g.val u L R) (hh : RealSingularFrames h.val (u ^ 2) L' R') :
    Real.sqrt (‖g.val.det‖ ^ (m-1)) • realSource m c g =
      Real.sqrt (triangularWeight 2 (u ^ 2)) • realTarget m c h := by
  have hu : ∀ i, 0 < (u ^ 2) i := fun i => pow_pos (hg.pos i) 2
  have hg' : HasSingularSquares (complexifyRealGL g).val (u ^ 2) := hg.complexify
  have hh' : HasSingularSquares (complexifyRealGL h).val ((u ^ 2) ^ 2) := hh.complexify
  have hd : ‖(complexifyRealGL g).val.det‖ = ‖g.val.det‖ := by
    change ‖((ι).mapMatrix g.val).det‖ = _
    rw [← RingHom.map_det]
    exact Complex.norm_real _
  have hn := pow_ne_zero (m-1) (norm_ne_zero_iff.mpr (GeneralLinearGroup.det_ne_zero g))
  change _ • realSourceMatrix c (complexifyRealGL g).val =
    _ • radialCutoff 1 c (complexifyRealGL h).val
  rw [realSourceMatrix, smul_smul, ← Real.sqrt_mul (by positivity), normalizedWeight,
    hd, show (m-1)*(2-1) = m-1 by simp, mul_div_cancel₀ _ hn, hg'.radialWeight_eq (by decide) hu,
    radialCutoff, radialCutoff, ite_eq_left (complexifyRealGL g).isUnit,
    ite_eq_left (complexifyRealGL h).isUnit, radialHeight_transfer 2 hu hg' hh']

end Langlands.KazhdanPatterson.KPArchRadial
