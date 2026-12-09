import Langlands.Shimura.Unitary.HarrisBallClosedAction
import Langlands.Shimura.Unitary.HarrisBallUnitaryPolynomial
import Langlands.Shimura.Unitary.HarrisBallCartan
import Langlands.Shimura.Unitary.HarrisBoundarySphereHaar
import Batteries.Tactic.OpenPrivate

/-! # The fractional action on the Harris ball boundary -/

noncomputable section

open Matrix Metric Set WithLp MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura

/-- The Euclidean unit sphere in the affine chart of isotropic lines. -/
abbrev HarrisBallBoundary (m : ℕ) := sphere (0 : EuclideanSpace ℂ (Fin m)) 1

variable {r : ℕ} {I : Type} [DecidableEq I] {d : I}

local notation "m" => r + 1
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "S" => HarrisBallBoundary m
local notation "G" => HarrisUnitaryGroup (r + 2) I d
local notation "K" => harrisUnitaryCompact (r + 2) I d
local notation "A" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "J" => signatureMatrix (r + 2) m
local notation "b" => Fin.last m
local notation "ρ" => ballUnitaryMatrix m d

private theorem harrisBallNormSq_ofLp (v : E) :
    harrisBallNormSq v.ofLp = ‖v‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, harrisBallNormSq, Complex.normSq_eq_norm_sq]

private theorem boundary_normSq (z : S) : harrisBallNormSq z.val.ofLp = 1 := by
  rw [harrisBallNormSq_ofLp, mem_sphere_zero_iff_norm.mp z.property, one_pow]

/-- The denominator of the fractional action on an isotropic line. -/
def harrisBallBoundaryDenom (g : G) (z : S) : ℂ := ballDenom (ρ g) z.val.ofLp

theorem harrisBallBoundaryDenom_ne_zero (g : G) (z : S) : harrisBallBoundaryDenom g z ≠ 0 :=
  ballDenom_ne_zero_on_closedBall (harrisUnitaryMatrix_preserves_signature g)
    (boundary_normSq z).le

/-- The affine coordinates of the image of an isotropic line. -/
def harrisBallBoundaryAct (g : G) (z : S) : S := by
  let w := harrisBallCoordinates (ρ g, z.val.ofLp)
  have h := one_sub_ballNormSq_harrisBallCoordinates (harrisUnitaryMatrix_preserves_signature g)
    (harrisBallBoundaryDenom_ne_zero g z)
  change 1 - harrisBallNormSq w = _ at h
  rw [boundary_normSq z, sub_self, zero_div] at h
  refine ⟨toLp 2 w, mem_sphere_zero_iff_norm.mpr ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, ← harrisBallNormSq_ofLp]
  exact sub_eq_zero.mp h |>.symm

theorem harrisBallBoundaryAct_val (g : G) (z : S) :
    (harrisBallBoundaryAct g z).val.ofLp = harrisBallCoordinates (ρ g, z.val.ofLp) := rfl

theorem harrisBallBoundaryAct_one (z : S) :
    harrisBallBoundaryAct (1 : G) z = z := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  rw [harrisBallBoundaryAct_val, map_one, harrisBallCoordinates_one]

theorem harrisBallBoundaryAct_mul (g h : G) (z : S) :
    harrisBallBoundaryAct (g * h) z = harrisBallBoundaryAct g (harrisBallBoundaryAct h z) := by
  apply Subtype.ext
  change toLp 2 (harrisBallCoordinates (ρ (g * h), z.val.ofLp)) =
    toLp 2 (harrisBallCoordinates (ρ g, harrisBallCoordinates (ρ h, z.val.ofLp)))
  rw [map_mul, harrisBallCoordinates_mul ((mem_harrisBallCoordinateDomain_iff _ _).mpr
    (harrisBallBoundaryDenom_ne_zero h z))]

theorem harrisBallBoundaryDenom_mul (g h : G) (z : S) :
    harrisBallBoundaryDenom (g * h) z =
      harrisBallBoundaryDenom g (harrisBallBoundaryAct h z) * harrisBallBoundaryDenom h z := by
  unfold harrisBallBoundaryDenom
  rw [map_mul, ballDenom_mul (harrisBallBoundaryDenom_ne_zero h z), harrisBallBoundaryAct_val]

theorem continuous_harrisBallBoundaryAct :
    Continuous (fun p : G × S => harrisBallBoundaryAct p.1 p.2) := by
  apply continuous_induced_rng.2
  refine (PiLp.continuous_toLp 2 _).comp (continuousOn_harrisBallCoordinates.comp_continuous ?_ ?_)
  · exact (continuous_ballUnitaryMatrix.comp continuous_fst).prodMk
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd))
  · intro p
    exact (mem_harrisBallCoordinateDomain_iff _ _).mpr (harrisBallBoundaryDenom_ne_zero p.1 p.2)

theorem continuous_harrisBallBoundaryDenom :
    Continuous (fun p : G × S => harrisBallBoundaryDenom p.1 p.2) := by
  unfold harrisBallBoundaryDenom ballDenom
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Fin.sum_univ_castSucc (n := m), ballColumn_castSucc, ballColumn_last, mul_one]
  have hmat (i : Fin (r + 2)) : Continuous (fun p : G × S => ρ p.1 b i) :=
    (continuous_apply i).comp ((continuous_apply b).comp
      (continuous_ballUnitaryMatrix.comp continuous_fst))
  have hz (i : Fin m) : Continuous (fun p : G × S => p.2.val.ofLp i) :=
    (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_snd)
  exact (continuous_finsetSum _ (fun i _ => (hmat i.castSucc).mul (hz i))).add (hmat b)

private theorem compact_matrix_offDiagonal (k : K) (i : Fin m) :
    ρ k.val b i.castSucc = 0 ∧ ρ k.val i.castSucc b = 0 := by
  have hk := (mem_harrisUnitaryCompact_iff_commute.mp k.property)
  have hrow := congrFun₂ hk b i.castSucc
  have hcol := congrFun₂ hk i.castSucc b
  change (ρ k.val * J) b i.castSucc = (J * ρ k.val) b i.castSucc at hrow
  change (ρ k.val * J) i.castSucc b = (J * ρ k.val) i.castSucc b at hcol
  simp only [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.val_last,
    Fin.val_castSucc, lt_irrefl, i.isLt, ite_false, ite_true, mul_one, one_mul, neg_one_mul,
    mul_neg] at hrow hcol
  constructor
  · linear_combination (1 / 2 : ℂ) * hrow
  · linear_combination (-1 / 2 : ℂ) * hcol

private theorem ballDenom_compact (k : K) (z : Fin m → ℂ) :
    ballDenom (ρ k.val) z = ρ k.val b b := by
  simp [ballDenom, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, compact_matrix_offDiagonal]

private theorem norm_compact_matrix_last (k : K) : ‖ρ k.val b b‖ = 1 := by
  let a := ρ k.val
  have hd := ballDenom_ne_zero_on_closedBall (harrisUnitaryMatrix_preserves_signature k.val)
    (z := 0) (by simp [harrisClosedBallSet, harrisBallNormSq])
  have h := one_sub_ballNormSq_harrisBallCoordinates
    (harrisUnitaryMatrix_preserves_signature k.val) hd
  have hK := (ballUnitaryCompactMatrix_mem (r := m) k).2
  change harrisBallCoordinates (a, 0) = 0 at hK
  change 1 - harrisBallNormSq (harrisBallCoordinates (a, 0)) =
    (1 - harrisBallNormSq 0) / Complex.normSq (ballDenom (ρ k.val) 0) at h
  rw [hK, ballDenom_compact] at h
  have hsq : Complex.normSq (a b b) = 1 := by
    simpa [harrisBallNormSq, one_div, inv_eq_one] using h.symm
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rwa [one_pow, ← Complex.normSq_eq_norm_sq])

theorem norm_harrisBallBoundaryDenom_compact (k : K) (z : S) :
    ‖harrisBallBoundaryDenom k.val z‖ = 1 := by
  rw [harrisBallBoundaryDenom, ballDenom_compact, norm_compact_matrix_last]

/-- The base direction used to describe the compact orbit of the sphere. -/
def harrisBallBoundaryBase (r : ℕ) : HarrisBallBoundary (r + 1) :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

open private positiveCompact positiveCompact_mem positiveCompact_matrix blockExtension
  exists_unitary_first_column from Langlands.Shimura.Unitary.HarrisBallCartan in
/-- The compact isotropy subgroup is transitive on the boundary. -/
theorem exists_harrisBallBoundaryAct_compact (z : S) :
    ∃ k : K, harrisBallBoundaryAct k.val (harrisBallBoundaryBase r) = z := by
  obtain ⟨U, hU⟩ := exists_unitary_first_column z.val (mem_sphere_zero_iff_norm.mp z.property)
  let k : K := ⟨positiveCompact U, positiveCompact_mem U⟩
  refine ⟨k, Subtype.ext (WithLp.ofLp_injective 2 ?_)⟩
  rw [harrisBallBoundaryAct_val, show ρ k.val = _ from positiveCompact_matrix U]
  rw [← hU]
  funext i
  rw [harrisBallCoordinates_apply]
  simp [harrisBallBoundaryBase, EuclideanSpace.single, ballDenom, mulVec, dotProduct,
    Fin.sum_univ_castSucc, blockExtension]

private def compactBoundaryMatrix (k : K) : Matrix (Fin m) (Fin m) ℂ :=
  (ρ k.val b b)⁻¹ • (ρ k.val).submatrix Fin.castSucc Fin.castSucc

private theorem compactBoundaryMatrix_mem_unitary (k : K) :
    compactBoundaryMatrix k ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  let a := ρ k.val
  let A₀ := a.submatrix Fin.castSucc Fin.castSucc
  have hu : star A₀ * A₀ = 1 := by
    ext i j
    have hij := congrFun₂ (harrisUnitaryMatrix_preserves_signature k.val) i.castSucc j.castSucc
    change (star a * J * a) i.castSucc j.castSucc = J i.castSucc j.castSucc at hij
    have hlast : a b j.castSucc = 0 := (compact_matrix_offDiagonal k j).1
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hij
    simp only [hlast, mul_zero, add_zero, signatureMatrix, Matrix.mul_diagonal,
      Fin.val_castSucc, (Fin.is_lt _), ite_true, mul_one, diagonal_apply] at hij
    simpa [A₀, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply] using hij
  have hnorm : Complex.normSq (a b b) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact congrArg (· ^ (2 : ℕ)) (norm_compact_matrix_last k) |>.trans (one_pow _)
  have hscalar : star (a b b)⁻¹ * (a b b)⁻¹ = 1 := by
    have hconj : star (a b b) * a b b = 1 := by
      change (starRingEnd ℂ) (a b b) * a b b = 1
      rw [← Complex.normSq_eq_conj_mul_self, hnorm, Complex.ofReal_one]
    rw [star_inv₀, ← mul_inv, hconj, inv_one]
  rw [Matrix.mem_unitaryGroup_iff']
  change star ((a b b)⁻¹ • A₀) * ((a b b)⁻¹ • A₀) = 1
  rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hscalar, one_smul, hu]

private theorem harrisBallBoundaryAct_compact_val (k : K) (z : S) :
    (harrisBallBoundaryAct k.val z).val.ofLp = compactBoundaryMatrix k *ᵥ z.val.ofLp := by
  rw [harrisBallBoundaryAct_val, harrisBallCoordinates_eq, ballDenom_compact,
    compactBoundaryMatrix, smul_mulVec]
  congr 1
  funext i
  rw [ballTop_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp [Matrix.mulVec, dotProduct, compact_matrix_offDiagonal]

open private boundaryMatrix from Langlands.Shimura.Unitary.HarrisBoundarySphereHaar in
/-- The compact action on the isotropic directions preserves the polar sphere measure. -/
theorem measurePreserving_harrisBallBoundaryAct_compact (k : K) :
    MeasurePreserving (harrisBallBoundaryAct k.val) (harrisBoundarySphereMeasure m)
      (harrisBoundarySphereMeasure m) := by
  let B := compactBoundaryMatrix k
  have hB := Matrix.transpose_mem_unitaryGroup_iff.mpr (compactBoundaryMatrix_mem_unitary k)
  let u : Langlands.Archimedean.unitaryCompact ℂ m :=
    ⟨Unitary.toUnits ⟨Bᵀ, hB⟩, hB⟩
  have hact : harrisBallBoundaryAct k.val = harrisBoundaryRotate u := by
    funext z
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    rw [harrisBallBoundaryAct_compact_val, harrisBoundaryRotate_val, ofLp_toLp]
    change B *ᵥ z.val.ofLp = z.val.ofLp ᵥ* Bᵀ
    rw [Matrix.vecMul_transpose]
  rw [hact]
  exact measurePreserving_harrisBoundaryRotate u

end Langlands.Shimura
