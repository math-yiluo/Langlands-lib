import Langlands.Covering.KazhdanPatterson.KPArchimedeanLU
import Langlands.Covering.KazhdanPatterson.KPLocalCellVectors
import Langlands.Covering.KazhdanPatterson.KPLocalCellLevel
import Langlands.Covering.GenuineUnipotentLifts
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smoothness of cell vectors on covers of `GL_r` over `ℝ` and `ℂ`

Let `q : E → GL_r(F)` be a cover of `GL_r(F)`, `F` the real or the complex numbers, which is a
local homeomorphism with central kernel of exponent `n`. Assume `IsKPCellData q H N N'`. Assume
further that the subgroup `N` lifts the upper unitriangular group and contains every element
sufficiently near `1` over that group, that `N'` contains the image of a continuous section of `q`
over the lower unitriangular group, and that `H` contains `x^(2n)` for every `x` over the diagonal
torus. Let `Φ` be the cell vector `kpCellVector H N N' μ (β ∘ q)` of `KPLocalCellVectors`, built
from a continuous character `μ` of `H` and a smooth compactly supported function `β` on matrices.
Under these hypotheses this module proves that `Φ` is smooth in the archimedean sense: near every
point `g`, the function `y ↦ Φ(g y)` is a smooth function of the matrix `q y`
(`exists_contDiff_kpCellVector_slice`). Without them this can fail: for `GL_1(ℝ)` with `q` the
identity, `H = N = N' = {1}` and `β(1) ≠ 0`, the cell vector is nonzero exactly at the identity,
hence not continuous.

The proof uses three ingredients.

* For `x`, `y` with central commutator `c` with `c ^ n = 1`, `(x y)^(2n) = x^(2n) y^(2n)`
  (`mul_pow_two_mul_of_commutator_pow`). Hence `d ↦ (lift of diag d)^(2n)` is a homomorphism
  `torusPowerHom` from `(F^r)ˣ` to `E` over `d ↦ diag(d^(2n))`, and it is continuous.
* A continuous homomorphism from `(F^r)ˣ` to `ℂˣ` is smooth (the Library theorem
  `LinearLieGroup.finiteDimensionalUnitHomSmooth`), so `μ ∘ torusPowerHom` is smooth
  (`contDiffOn_unitHom`).
* Near the identity every matrix is `(1 + X) (1 + Z)` with `X` upper triangular and `Z` strictly
  lower triangular depending smoothly on it, and every element of `F^r` near `1` has a smooth
  `2n`-th root (`KPArchimedeanLU`).
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Topology Langlands.GeneralLinear
open scoped ContDiff Manifold

section Commutator

variable {G : Type*} [Group G]

/-- If the commutator `c = x y x⁻¹ y⁻¹` is central, then `(x y)^m c^(m choose 2) = x^m y^m`. -/
theorem mul_pow_mul_commutator_pow {x y : G} (hc : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center G)
    (m : ℕ) : (x * y) ^ m * (x * y * x⁻¹ * y⁻¹) ^ m.choose 2 = x ^ m * y ^ m := by
  set c := x * y * x⁻¹ * y⁻¹ with hcdef
  have hcz : ∀ (k : ℕ) (z : G), z * c ^ k = c ^ k * z := fun k z =>
    Subgroup.mem_center_iff.mp (pow_mem hc k) z
  have hyx : y * x * c = x * y := by
    rw [show y * x * c = c * (y * x) by simpa using hcz 1 (y * x), hcdef]
    group
  have aux : ∀ m : ℕ, y ^ m * x * c ^ m = x * y ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc y ^ (m + 1) * x * c ^ (m + 1) = y * (y ^ m * x * c ^ m) * c := by
            rw [pow_succ' y, pow_succ c]
            simp only [mul_assoc]
        _ = y * x * (y ^ m * c) := by rw [ih]; simp only [mul_assoc]
        _ = y * x * c * y ^ m := by rw [show y ^ m * c = c * y ^ m by simpa using hcz 1 (y ^ m)]
                                    simp only [mul_assoc]
        _ = x * y ^ (m + 1) := by rw [hyx, pow_succ' y, mul_assoc]
  induction m with
  | zero => simp
  | succ m ih =>
    have hch : (m + 1).choose 2 = m + m.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    calc (x * y) ^ (m + 1) * c ^ (m + 1).choose 2
        = (x * y) ^ m * ((x * y * c ^ m) * c ^ m.choose 2) := by
          rw [hch, pow_add c, pow_succ (x * y) m]
          simp only [mul_assoc]
      _ = (x * y) ^ m * c ^ m.choose 2 * (x * y * c ^ m) := by
          rw [hcz (m.choose 2) (x * y * c ^ m)]
          simp only [mul_assoc]
      _ = x ^ m * (y ^ m * x * c ^ m) * y := by
          rw [ih, show x * y * c ^ m = x * c ^ m * y by
            rw [mul_assoc x y, hcz m y, ← mul_assoc]]
          simp only [mul_assoc]
      _ = x ^ (m + 1) * y ^ (m + 1) := by
          rw [aux m, pow_succ x, pow_succ y]
          simp only [mul_assoc]

/-- If the commutator `c = x y x⁻¹ y⁻¹` is central and `c ^ n = 1`, then
`(x y)^(2n) = x^(2n) y^(2n)`. -/
theorem mul_pow_two_mul_of_commutator_pow {x y : G} (hc : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center G)
    {n : ℕ} (hn : (x * y * x⁻¹ * y⁻¹) ^ n = 1) : (x * y) ^ (2 * n) = x ^ (2 * n) * y ^ (2 * n) := by
  have h := mul_pow_mul_commutator_pow hc (2 * n)
  have hch : (2 * n).choose 2 = n * (2 * n - 1) := by
    rw [Nat.choose_two_right, show 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  rw [hch, pow_mul (x * y * x⁻¹ * y⁻¹) n, hn, one_pow, mul_one] at h
  exact h

end Commutator

section TorusPower

variable {r : ℕ} {F : Type*} [Field F]

/-- The diagonal torus of `GL_r(F)`, parametrized by the units of the algebra `F^r`. -/
def diagonalUnitsGL : (Fin r → F)ˣ →* GeneralLinear r F :=
  (GroupScheme.GeneralLinear.diagonalMatrixUnits F).comp MulEquiv.piUnits.toMonoidHom

@[simp]
theorem diagonalUnitsGL_val (d : (Fin r → F)ˣ) :
    (diagonalUnitsGL d : Matrix (Fin r) (Fin r) F) = Matrix.diagonal (d : Fin r → F) := rfl

theorem diagonalUnitsGL_mem_range (d : (Fin r → F)ˣ) :
    diagonalUnitsGL d ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits F).range :=
  ⟨_, rfl⟩

variable {E : Type*} [Group E] (q : E →* GeneralLinear r F)
  (hsurj : Function.Surjective q) (hcen : q.ker ≤ Subgroup.center E) {n : ℕ}
  (hpow : ∀ z ∈ q.ker, z ^ n = 1)

include hcen hpow in
/-- Two elements of `E` with the same image have the same `2n`-th power. -/
theorem pow_two_mul_eq_of_projection_eq {x x' : E} (h : q x = q x') :
    x ^ (2 * n) = x' ^ (2 * n) := by
  have hk : x⁻¹ * x' ∈ q.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  have hcomm : Commute x (x⁻¹ * x') := Subgroup.mem_center_iff.mp (hcen hk) x
  rw [show x' = x * (x⁻¹ * x') by group, hcomm.mul_pow, pow_mul' (x⁻¹ * x'), hpow _ hk,
    one_pow, mul_one]

include hcen hpow in
/-- Elements over the diagonal torus satisfy `(x y)^(2n) = x^(2n) y^(2n)`. -/
theorem torus_mul_pow_two_mul {x y : E}
    (hx : q x ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits F).range)
    (hy : q y ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits F).range) :
    (x * y) ^ (2 * n) = x ^ (2 * n) * y ^ (2 * n) := by
  have hk : x * y * x⁻¹ * y⁻¹ ∈ q.ker := by
    obtain ⟨d, hd⟩ := hx
    obtain ⟨d', hd'⟩ := hy
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, ← hd, ← hd', ← map_inv,
      ← map_inv, ← map_mul, ← map_mul, ← map_mul, mul_comm d d', mul_inv_cancel_right,
      mul_inv_cancel, map_one]
  exact mul_pow_two_mul_of_commutator_pow (hcen hk) (hpow _ hk)

/-- The homomorphism `d ↦ x_d ^ (2n)` from `(F^r)ˣ` to `E`, where `x_d` is any element of `E` over
the diagonal matrix `diag(d)`. -/
def torusPowerHom : (Fin r → F)ˣ →* E where
  toFun d := (Classical.choose (hsurj (diagonalUnitsGL d))) ^ (2 * n)
  map_one' := by
    rw [pow_two_mul_eq_of_projection_eq q hcen hpow
      ((Classical.choose_spec (hsurj (diagonalUnitsGL 1))).trans (by rw [map_one, map_one])), one_pow]
  map_mul' d d' := by
    have h1 := Classical.choose_spec (hsurj (diagonalUnitsGL d))
    have h2 := Classical.choose_spec (hsurj (diagonalUnitsGL d'))
    have h3 := Classical.choose_spec (hsurj (diagonalUnitsGL (d * d')))
    have h4 : q (Classical.choose (hsurj (diagonalUnitsGL (d * d')))) =
        q (Classical.choose (hsurj (diagonalUnitsGL d)) * Classical.choose (hsurj (diagonalUnitsGL d'))) := by
      rw [h3, map_mul, map_mul, h1, h2]
    change (Classical.choose (hsurj (diagonalUnitsGL (d * d')))) ^ (2 * n) =
      (Classical.choose (hsurj (diagonalUnitsGL d))) ^ (2 * n) *
        (Classical.choose (hsurj (diagonalUnitsGL d'))) ^ (2 * n)
    rw [pow_two_mul_eq_of_projection_eq q hcen hpow h4,
      torus_mul_pow_two_mul q hcen hpow (by rw [h1]; exact diagonalUnitsGL_mem_range d)
        (by rw [h2]; exact diagonalUnitsGL_mem_range d')]

theorem projection_torusPowerHom (d : (Fin r → F)ˣ) :
    q (torusPowerHom q hsurj hcen hpow d) = diagonalUnitsGL (d ^ (2 * n)) := by
  change q ((Classical.choose (hsurj (diagonalUnitsGL d))) ^ (2 * n)) = _
  rw [map_pow, Classical.choose_spec (hsurj (diagonalUnitsGL d)), map_pow]

end TorusPower

section TorusContinuity

variable {r : ℕ} {F : Type*} [RCLike F]

theorem continuous_diagonalUnitsGL : Continuous (diagonalUnitsGL (r := r) (F := F)) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (Units.continuous_val).matrix_diagonal
  · simp only [← map_inv, diagonalUnitsGL_val]
    exact Units.continuous_coe_inv.matrix_diagonal

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (q : E →* GeneralLinear r F) (hq : IsLocalHomeomorph q)
  (hsurj : Function.Surjective q) (hcen : q.ker ≤ Subgroup.center E) {n : ℕ} [NeZero n]
  (hpow : ∀ z ∈ q.ker, z ^ n = 1)

include hq in
theorem continuous_torusPowerHom : Continuous (torusPowerHom q hsurj hcen hpow) := by
  have hn : ((n : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact Langlands.Covering.GenuineAutomorphic.continuous_lift_of_isLocalHomeomorph hq
    (powerMapOpenAtOne_units (F := F) (R := Fin r → F) n hn) hcen hpow
    ((diagonalUnitsGL (r := r) (F := F)).comp (powMonoidHom (2 * n)))
    (continuous_diagonalUnitsGL.comp (continuous_pow (2 * n))) _
    (projection_torusPowerHom q hsurj hcen hpow)

end TorusContinuity

section UnitCharacter

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] [CompleteSpace R]

/-- The inverse of the coercion `Rˣ → R`, extended arbitrarily off the units. -/
def unitsSymm : R → Rˣ :=
  ((Units.isOpenEmbedding_val (R := R)).toOpenPartialHomeomorph _).symm

omit [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] in
theorem unitsSymm_val (u : Rˣ) : unitsSymm (u : R) = u :=
  (Units.isOpenEmbedding_val (R := R)).toOpenPartialHomeomorph_left_inv _

omit [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] in
theorem val_unitsSymm {x : R} (hx : IsUnit x) : (unitsSymm x : R) = x := by
  obtain ⟨u, rfl⟩ := hx
  rw [unitsSymm_val]

omit [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] in
theorem continuousOn_unitsSymm : ContinuousOn (unitsSymm (R := R)) {x | IsUnit x} := by
  have h := ((Units.isOpenEmbedding_val (R := R)).toOpenPartialHomeomorph _).continuousOn_symm
  rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target] at h

/-- A continuous homomorphism `χ : Rˣ → ℂˣ` is smooth: `x ↦ χ(x)` is smooth on the units of `R`. -/
theorem contDiffOn_unitHom (χ : Rˣ →* ℂˣ) (hχ : Continuous χ) :
    ContDiffOn ℝ ∞ (fun x : R => ((χ (unitsSymm x) : ℂˣ) : ℂ)) {x | IsUnit x} := by
  let : MeasurableSpace Rˣ := borel _
  have : BorelSpace Rˣ := ⟨rfl⟩
  have : LocallyCompactSpace Rˣ := (Units.isOpenEmbedding_val (R := R)).locallyCompactSpace
  have hs := LinearLieGroup.finiteDimensionalUnitHomSmooth R Rˣ ℂ MeasureTheory.Measure.haar χ hχ
  have hv : ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, ℂ) ∞ (fun u : Rˣ => ((χ u : ℂˣ) : ℂ)) :=
    Units.contMDiff_val.comp hs
  have hsymm := contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, R)) (n := ∞)
    (Units.isOpenEmbedding_val (R := R))
  have h := hv.comp_contMDiffOn hsymm
  exact contMDiffOn_iff_contDiffOn.mp h

end UnitCharacter

section TriangularTorus

variable {r : ℕ} {F : Type*} [Field F]

/-- The diagonal entries of an invertible upper triangular matrix form a unit of `F^r`. -/
theorem exists_diagonalUnitsGL_diag {b : GeneralLinear r F} (hb : b ∈ upperTriangularSubgroup r F) :
    ∃ d : (Fin r → F)ˣ, ∀ i, (d : Fin r → F) i = b i i := by
  have hb' : (b : Matrix (Fin r) (Fin r) F).IsUpperTriangular := hb
  have hdet : IsUnit (b : Matrix (Fin r) (Fin r) F).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp b.isUnit
  rw [Matrix.det_of_isUpperTriangular hb'] at hdet
  have hne : ∀ i, (b : Matrix (Fin r) (Fin r) F) i i ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp hdet.ne_zero) i (Finset.mem_univ i)
  refine ⟨⟨fun i => (b : Matrix (Fin r) (Fin r) F) i i,
    fun i => ((b : Matrix (Fin r) (Fin r) F) i i)⁻¹, ?_, ?_⟩, fun i => rfl⟩
  · funext i
    exact mul_inv_cancel₀ (hne i)
  · funext i
    exact inv_mul_cancel₀ (hne i)

/-- If `d` is the diagonal of the upper triangular `b`, then `diag(d)⁻¹ b` is upper
unitriangular. -/
theorem inv_diagonalUnitsGL_mul_mem_upperUnipotent {b : GeneralLinear r F}
    (hb : b ∈ upperTriangularSubgroup r F) {d : (Fin r → F)ˣ}
    (hd : ∀ i, (d : Fin r → F) i = b i i) : (diagonalUnitsGL d)⁻¹ * b ∈ upperUnipotent r F := by
  have hval : (((diagonalUnitsGL d)⁻¹ * b : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
      Matrix.diagonal ((d⁻¹ : (Fin r → F)ˣ) : Fin r → F) * (b : Matrix (Fin r) (Fin r) F) := by
    rw [Units.val_mul, ← map_inv diagonalUnitsGL d, diagonalUnitsGL_val]
  rw [mem_upperUnipotent_iff]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change (((diagonalUnitsGL d)⁻¹ * b : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) i j = 0
    have h0 : (b : Matrix (Fin r) (Fin r) F) i j = 0 := (mem_upperTriangularSubgroup_iff b).mp hb i j hij
    rw [hval, Matrix.diagonal_mul, h0, mul_zero]
  · change (((diagonalUnitsGL d)⁻¹ * b : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) i i = 1
    have h1 : (b : Matrix (Fin r) (Fin r) F) i i = (d : Fin r → F) i := (hd i).symm
    rw [hval, Matrix.diagonal_mul, h1]
    exact congrFun (Units.inv_mul d) i

/-- The upper triangular subgroup is closed. -/
theorem upperTriangularSubgroup_isClosed [TopologicalSpace F] [T2Space F] :
    IsClosed (upperTriangularSubgroup r F : Set (GeneralLinear r F)) := by
  have : (upperTriangularSubgroup r F : Set (GeneralLinear r F)) =
      ⋂ i : Fin r, ⋂ j : Fin r, ⋂ (_ : j < i),
        {g : GeneralLinear r F | (g : Matrix (Fin r) (Fin r) F) i j = 0} := by
    ext g
    simp only [SetLike.mem_coe, mem_upperTriangularSubgroup_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

end TriangularTorus

section LowerUnit

variable {r : ℕ} {R : Type*} [CommRing R]

/-- The strictly lower triangular part of a matrix. -/
def strictLowerPart (A : Matrix (Fin r) (Fin r) R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => if j < i then A i j else 0

theorem strictLowerPart_eq_self {A : Matrix (Fin r) (Fin r) R}
    (hA : ∀ i j, i ≤ j → A i j = 0) : strictLowerPart A = A := by
  ext i j
  simp only [strictLowerPart, Matrix.of_apply]
  split_ifs with h
  · rfl
  · exact (hA i j (not_lt.mp h)).symm

theorem one_add_strictLowerPart_apply_of_lt (A : Matrix (Fin r) (Fin r) R) {i j : Fin r}
    (h : i < j) : (1 + strictLowerPart A) i j = 0 := by
  simp [strictLowerPart, Matrix.one_apply_ne h.ne, not_lt.mpr h.le]

theorem one_add_strictLowerPart_apply_self (A : Matrix (Fin r) (Fin r) R) (i : Fin r) :
    (1 + strictLowerPart A) i i = 1 := by
  simp [strictLowerPart]

theorem det_one_add_strictLowerPart (A : Matrix (Fin r) (Fin r) R) :
    (1 + strictLowerPart A).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij =>
    one_add_strictLowerPart_apply_of_lt A (OrderDual.toDual_lt_toDual.mp hij)]
  exact Finset.prod_eq_one fun i _ => one_add_strictLowerPart_apply_self A i

/-- The lower unitriangular matrix `1 + (strictly lower part of A)`, as an invertible matrix. -/
def lowerUnitOf (A : Matrix (Fin r) (Fin r) R) : GeneralLinear r R where
  val := 1 + strictLowerPart A
  inv := (1 + strictLowerPart A).adjugate
  val_inv := by rw [Matrix.mul_adjugate, det_one_add_strictLowerPart, one_smul]
  inv_val := by rw [Matrix.adjugate_mul, det_one_add_strictLowerPart, one_smul]

@[simp]
theorem lowerUnitOf_val (A : Matrix (Fin r) (Fin r) R) :
    (lowerUnitOf A : Matrix (Fin r) (Fin r) R) = 1 + strictLowerPart A := rfl

theorem lowerUnitOf_mem (A : Matrix (Fin r) (Fin r) R) : lowerUnitOf A ∈ lowerUnipotent r R :=
  (mem_lowerUnipotent_iff r R _).mpr ⟨fun _ _ h => one_add_strictLowerPart_apply_of_lt A h,
    fun i => one_add_strictLowerPart_apply_self A i⟩

theorem lowerUnitOf_zero : lowerUnitOf (0 : Matrix (Fin r) (Fin r) R) = 1 := by
  apply Units.ext
  ext i j
  simp [strictLowerPart]

theorem lowerUnitOf_val_of_mem {l : GeneralLinear r R} (hl : l ∈ lowerUnipotent r R) :
    lowerUnitOf (l : Matrix (Fin r) (Fin r) R) = l := by
  rw [mem_lowerUnipotent_iff] at hl
  apply Units.ext
  rw [lowerUnitOf_val]
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [one_add_strictLowerPart_apply_of_lt _ h]
    exact (hl.1 i j h).symm
  · rw [one_add_strictLowerPart_apply_self]
    exact (hl.2 i).symm
  · simp [strictLowerPart, Matrix.one_apply_ne h.ne', h]

theorem continuous_lowerUnitOf [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (lowerUnitOf (r := r) (R := R)) := by
  have hS : Continuous (strictLowerPart (r := r) (R := R)) := by
    refine continuous_matrix fun i j => ?_
    by_cases h : j < i
    · simp only [strictLowerPart, Matrix.of_apply, h, ↓reduceIte]
      exact continuous_id.matrix_elem i j
    · simp only [strictLowerPart, Matrix.of_apply, h, ↓reduceIte]
      exact continuous_const
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · show Continuous fun A => (1 : Matrix (Fin r) (Fin r) R) + strictLowerPart A
    exact continuous_const.add hS
  · show Continuous fun A => ((1 : Matrix (Fin r) (Fin r) R) + strictLowerPart A).adjugate
    exact (continuous_const.add hS).matrix_adjugate

end LowerUnit

section CellValue

variable {E : Type*} [Group E] {r : ℕ} {R : Type*} [CommRing R]
  {q : E →* GeneralLinear r R} {H N N' : Subgroup E}

open Classical in
/-- The value of a cell vector at `τ u l`, `τ` over the diagonal torus, `u ∈ N`, `l ∈ N'`. -/
theorem kpCellVector_torus_mul_mul (hc : IsKPCellData q H N N') (lam : H →* ℂˣ) (φ : E → ℂ)
    {τ u l : E} (hτ : q τ ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits R).range)
    (hu : u ∈ N) (hl : l ∈ N') :
    kpCellVector H N N' lam φ (τ * u * l) =
      if hτH : τ ∈ H then (lam ⟨τ, hτH⟩ : ℂ) * φ l else 0 := by
  split_ifs with hτH
  · exact kpCellVector_apply lam φ hc ⟨τ, hτH⟩ ⟨u, hu⟩ ⟨l, hl⟩
  · by_contra hne
    obtain ⟨h, u', l', he, -⟩ := exists_of_kpCellVector_ne_zero lam φ hc hne
    obtain ⟨h1, -, -⟩ := hc.eq_of_mul_eq_of_torus hτ (hc.torus h h.2) hu u'.2 hl l'.2 he
    exact hτH (h1 ▸ h.2)

end CellValue

section Bump

/-- A product `b · G` with `b` smooth, `G` smooth on an open set containing the closed support of
`b`, is smooth. -/
theorem contDiff_ofReal_mul_of_tsupport_subset {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {b : V → ℝ} {G : V → ℂ} {W : Set V} (hb : ContDiff ℝ ∞ b)
    (hG : ContDiffOn ℝ ∞ G W) (hW : IsOpen W) (hsub : tsupport b ⊆ W) :
    ContDiff ℝ ∞ fun x => (b x : ℂ) * G x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ W
  · have hb' : ContDiff ℝ ∞ fun x => (b x : ℂ) := Complex.ofRealCLM.contDiff.comp hb
    exact hb'.contDiffAt.mul (hG.contDiffAt (hW.mem_nhds hx))
  · have h0 : (fun x => (b x : ℂ) * G x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hsub h)] with y hy
      rw [hy, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h0

end Bump

section Slice

open scoped Matrix.Norms.Operator Pointwise

variable {r : ℕ} {F : Type*} [RCLike F]
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {q : E →* GeneralLinear r F} (hq : IsLocalHomeomorph q)
  (hsurj : Function.Surjective q) (hcen : q.ker ≤ Subgroup.center E) {n : ℕ} [NeZero n]
  (hpow : ∀ z ∈ q.ker, z ^ n = 1)
  {H N N' : Subgroup E} (hc : IsKPCellData q H N N')
  (hNlift : ∀ u ∈ upperUnipotent r F, ∃ x ∈ N, q x = u)
  (hNloc : ∀ᶠ x in 𝓝 (1 : E), q x ∈ upperUnipotent r F → x ∈ N)
  {lN : lowerUnipotent r F → E} (hlN : Continuous lN) (hlNmem : ∀ l, lN l ∈ N')
  (hlNq : ∀ l, q (lN l) = l)
  (hH : ∀ x : E, q x ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits F).range →
    x ^ (2 * n) ∈ H)
  {μ : H →* ℂˣ} (hμ : Continuous μ)
  {β : Matrix (Fin r) (Fin r) F → ℂ} (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)

omit [TopologicalSpace E] [IsTopologicalGroup E] [NeZero n] in
include hH in
theorem torusPowerHom_mem (d : (Fin r → F)ˣ) : torusPowerHom q hsurj hcen hpow d ∈ H := by
  show (Classical.choose (hsurj (diagonalUnitsGL d))) ^ (2 * n) ∈ H
  apply hH
  rw [Classical.choose_spec (hsurj (diagonalUnitsGL d))]
  exact diagonalUnitsGL_mem_range d

include hq hsurj hcen hpow hc hNloc hlN hlNmem hlNq hH hμ hβ in
/-- The slice of a cell vector at a point `τ u₀ m` with `q(τ)` diagonal, `u₀ ∈ N` and `m ∈ N'`,
a point above the open Bruhat cell `B N⁻`. The element `τ` need not lie in `H`; the slice is then
the zero function near `τ u₀ m`. -/
theorem exists_contDiff_kpCellVector_slice_of_mul_mul {τ u₀ m : E}
    (hτ : q τ ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits F).range) (hu₀ : u₀ ∈ N)
    (hm : m ∈ N') :
    ∃ k : Matrix (Fin r) (Fin r) F → ℂ, ContDiff ℝ ∞ k ∧
      ∀ᶠ y in 𝓝 (1 : E), kpCellVector H N N' μ (fun x => β (q x : Matrix (Fin r) (Fin r) F))
        (τ * u₀ * m * y) = k (q y : Matrix (Fin r) (Fin r) F) := by
  classical
  -- conjugation by `q m`
  let conj : Matrix (Fin r) (Fin r) F → Matrix (Fin r) (Fin r) F := fun A =>
    (q m : Matrix (Fin r) (Fin r) F) * A * (((q m)⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F)
  have hconj : ContDiff ℝ ∞ conj := (contDiff_const.mul contDiff_id).mul contDiff_const
  have hconjc : Continuous conj := hconj.continuous
  have hconj1 : conj 1 = 1 := by
    show (q m : Matrix (Fin r) (Fin r) F) * 1 *
      (((q m)⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) = 1
    rw [mul_one, Units.mul_inv]
  -- the triangular factorization and the roots
  obtain ⟨V, X, Z, hVo, h1V, hX1, hZ1, hXc, hZc, hXup, hZlow, hfac⟩ :=
    exists_upper_lower_near_one (R := F) (r := r)
  let diagL : Matrix (Fin r) (Fin r) F →L[ℝ] (Fin r → F) :=
    ({ toFun := fun B i => B i i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Matrix (Fin r) (Fin r) F →ₗ[ℝ] (Fin r → F)).toContinuousLinearMap
  have hdiagL : ∀ B i, diagL B i = B i i := fun _ _ => rfl
  let δ : Matrix (Fin r) (Fin r) F → (Fin r → F) := fun B => 1 + diagL (X B)
  have hδ : ContDiffOn ℝ ∞ δ V := contDiffOn_const.add (diagL.contDiff.comp_contDiffOn hXc)
  have hδ1 : δ 1 = 1 := by
    show 1 + diagL (X 1) = 1
    rw [hX1, map_zero, add_zero]
  have h2n : 2 * n ≠ 0 := mul_ne_zero two_ne_zero (NeZero.ne n)
  obtain ⟨Vρ, ρ, hVρo, h1Vρ, hρ1, hρc, hρpow⟩ := exists_root_near_one (R := Fin r → F) h2n
  -- the character on the torus
  let P := torusPowerHom q hsurj hcen hpow
  have hP : Continuous P := continuous_torusPowerHom q hq hsurj hcen hpow
  have hPH : ∀ d, P d ∈ H := torusPowerHom_mem hsurj hcen hpow hH
  let P' : (Fin r → F)ˣ →* H := P.codRestrict H hPH
  let χ : (Fin r → F)ˣ →* ℂˣ := μ.comp P'
  have hχ : Continuous χ := hμ.comp (hP.subtype_mk _)
  have hχs := contDiffOn_unitHom χ hχ
  -- the open set `W`
  let W : Set (Matrix (Fin r) (Fin r) F) :=
    (conj ⁻¹' V ∩ (δ ∘ conj) ⁻¹' Vρ) ∩ (ρ ∘ δ ∘ conj) ⁻¹' {x | IsUnit x}
  have hW1o : IsOpen (conj ⁻¹' V) := hVo.preimage hconjc
  have hδconj : ContinuousOn (δ ∘ conj) (conj ⁻¹' V) :=
    hδ.continuousOn.comp hconjc.continuousOn fun _ hA => hA
  have hW2o : IsOpen (conj ⁻¹' V ∩ (δ ∘ conj) ⁻¹' Vρ) :=
    hδconj.isOpen_inter_preimage hW1o hVρo
  have hρδconj : ContinuousOn (ρ ∘ δ ∘ conj) (conj ⁻¹' V ∩ (δ ∘ conj) ⁻¹' Vρ) :=
    hρc.continuousOn.comp (hδconj.mono Set.inter_subset_left) fun _ hA => hA.2
  have hWo : IsOpen W := hρδconj.isOpen_inter_preimage hW2o Units.isOpen
  have h1W : (1 : Matrix (Fin r) (Fin r) F) ∈ W := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show conj 1 ∈ V
      rw [hconj1]
      exact h1V
    · show δ (conj 1) ∈ Vρ
      rw [hconj1, hδ1]
      exact h1Vρ
    · show IsUnit (ρ (δ (conj 1)))
      rw [hconj1, hδ1, hρ1]
      exact isUnit_one
  -- the smooth function `G` on `W`
  let c : ℂ := if hτH : τ ∈ H then (μ ⟨τ, hτH⟩ : ℂ) else 0
  let G : Matrix (Fin r) (Fin r) F → ℂ := fun A =>
    c * (χ (unitsSymm (ρ (δ (conj A)))) : ℂ) *
      β ((1 + Z (conj A)) * (q m : Matrix (Fin r) (Fin r) F))
  have hG : ContDiffOn ℝ ∞ G W := by
    have hδW : ContDiffOn ℝ ∞ (δ ∘ conj) (conj ⁻¹' V) :=
      hδ.comp hconj.contDiffOn fun _ hA => hA
    have hρW : ContDiffOn ℝ ∞ (ρ ∘ δ ∘ conj) (conj ⁻¹' V ∩ (δ ∘ conj) ⁻¹' Vρ) :=
      hρc.comp (hδW.mono Set.inter_subset_left) fun _ hA => hA.2
    have hχW := hχs.comp (hρW.mono Set.inter_subset_left) (fun _ hA => hA.2 : Set.MapsTo
      (ρ ∘ δ ∘ conj) W {x | IsUnit x})
    have hZW : ContDiffOn ℝ ∞ (Z ∘ conj) (conj ⁻¹' V) := hZc.comp hconj.contDiffOn fun _ hA => hA
    have hβW : ContDiffOn ℝ ∞
        (fun A => β ((1 + Z (conj A)) * (q m : Matrix (Fin r) (Fin r) F))) (conj ⁻¹' V) :=
      hβ.comp_contDiffOn ((contDiffOn_const.add hZW).mul contDiffOn_const)
    exact (contDiffOn_const.mul hχW).mul (hβW.mono fun _ hA => hA.1.1)
  -- the bump function
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hWo 1 h1W
  let bump : ContDiffBump (1 : Matrix (Fin r) (Fin r) F) :=
    ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hbsub : tsupport bump ⊆ W := by
    intro x hx
    have hx' : x ∈ Metric.closedBall (1 : Matrix (Fin r) (Fin r) F) (ε / 2) := by
      rw [← bump.tsupport_eq]
      exact hx
    exact hεW (Metric.closedBall_subset_ball (by show ε / 2 < ε; linarith) hx')
  refine ⟨fun A => (bump A : ℂ) * G A,
    contDiff_ofReal_mul_of_tsupport_subset bump.contDiff hG hWo hbsub, ?_⟩
  -- the continuous maps `A ↦ h` and `A ↦ l₁`
  have hA : Continuous fun y : E => (q y : Matrix (Fin r) (Fin r) F) :=
    Units.continuous_val.comp hq.continuous
  have hA1 : (q (1 : E) : Matrix (Fin r) (Fin r) F) = 1 := by rw [map_one, Units.val_one]
  let hf : Matrix (Fin r) (Fin r) F → E := fun A => P (unitsSymm (ρ (δ (conj A))))
  let lsub : Matrix (Fin r) (Fin r) F → lowerUnipotent r F := fun B =>
    ⟨lowerUnitOf B, lowerUnitOf_mem B⟩
  have hlsub : Continuous lsub := continuous_lowerUnitOf.subtype_mk _
  let lf : Matrix (Fin r) (Fin r) F → E := fun A => lN (lsub (Z (conj A)))
  have hfc : ContinuousOn hf W :=
    hP.comp_continuousOn (continuousOn_unitsSymm.comp (hρδconj.mono Set.inter_subset_left)
      fun _ hA => hA.2)
  have hlc : ContinuousOn lf W :=
    ((hlN.comp hlsub).comp_continuousOn
      (hZc.continuousOn.comp hconjc.continuousOn fun _ hA => hA)).mono fun _ hA => hA.1.1
  have hus : unitsSymm (1 : Fin r → F) = 1 := by
    simpa using unitsSymm_val (R := Fin r → F) 1
  have hf1 : hf 1 = 1 := by
    show P (unitsSymm (ρ (δ (conj 1)))) = 1
    rw [hconj1, hδ1, hρ1, hus, map_one]
  have hl1 : lf 1 = 1 := by
    have hs : lsub (Z (conj 1)) = 1 := by
      apply Subtype.ext
      show lowerUnitOf (Z (conj 1)) = 1
      rw [hconj1, hZ1, lowerUnitOf_zero]
    show lN (lsub (Z (conj 1))) = 1
    rw [hs]
    exact hc.lower_ker _ (hlNmem 1) (by rw [hlNq]; rfl)
  let u : E → E := fun y =>
    (hf (q y : Matrix (Fin r) (Fin r) F))⁻¹ * (m * y * m⁻¹) * (lf (q y : Matrix (Fin r) (Fin r) F))⁻¹
  have hu1 : Tendsto u (𝓝 1) (𝓝 1) := by
    have h1' : ContinuousAt (fun y : E => hf (q y : Matrix (Fin r) (Fin r) F)) 1 :=
      (hfc.continuousAt (hWo.mem_nhds h1W)).comp_of_eq hA.continuousAt hA1
    have h2' : ContinuousAt (fun y : E => lf (q y : Matrix (Fin r) (Fin r) F)) 1 :=
      (hlc.continuousAt (hWo.mem_nhds h1W)).comp_of_eq hA.continuousAt hA1
    have hmid : Continuous fun y : E => m * y * m⁻¹ :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hcont : ContinuousAt u 1 := (h1'.inv.mul hmid.continuousAt).mul h2'.inv
    have hval : u 1 = 1 := by
      show (hf (q 1 : Matrix (Fin r) (Fin r) F))⁻¹ * (m * 1 * m⁻¹) *
        (lf (q 1 : Matrix (Fin r) (Fin r) F))⁻¹ = 1
      rw [hA1, hf1, hl1]
      group
    have := hcont.tendsto
    rwa [hval] at this
  have hNev : ∀ᶠ y in 𝓝 (1 : E), q (u y) ∈ upperUnipotent r F → u y ∈ N := hu1.eventually hNloc
  have hball : ∀ᶠ y in 𝓝 (1 : E),
      (q y : Matrix (Fin r) (Fin r) F) ∈ Metric.ball (1 : Matrix (Fin r) (Fin r) F) (ε / 4) := by
    have h := hA.continuousAt (x := 1)
    rw [ContinuousAt, hA1] at h
    exact h.eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hNev, hball] with y hyN hyb
  -- the computation at `y`
  set A : Matrix (Fin r) (Fin r) F := (q y : Matrix (Fin r) (Fin r) F) with hAdef
  have hAW : A ∈ W := hεW (Metric.ball_subset_ball (by linarith) hyb)
  have hbump1 : bump A = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hyb)
  set A' := conj A with hA'def
  have hA'V : A' ∈ V := hAW.1.1
  have hqz : (q (m * y * m⁻¹) : Matrix (Fin r) (Fin r) F) = A' := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
  set dd : (Fin r → F)ˣ := unitsSymm (ρ (δ A')) with hdddef
  have hdd : (dd : Fin r → F) = ρ (δ A') := val_unitsSymm hAW.2
  have hdd2 : ((dd ^ (2 * n) : (Fin r → F)ˣ) : Fin r → F) = δ A' := by
    rw [Units.val_pow_eq_pow_val, hdd, hρpow (δ A') hAW.1.2]
  have hqh : q (hf A) = diagonalUnitsGL (dd ^ (2 * n)) := projection_torusPowerHom q hsurj hcen hpow dd
  have hql : q (lf A) = lowerUnitOf (Z A') := hlNq _
  -- `q z (q l₁)⁻¹ = 1 + X A'`
  set b' : GeneralLinear r F := q (m * y * m⁻¹) * (lowerUnitOf (Z A'))⁻¹ with hb'def
  have hb'val : (b' : Matrix (Fin r) (Fin r) F) = 1 + X A' := by
    calc (b' : Matrix (Fin r) (Fin r) F)
        = A' * (((lowerUnitOf (Z A'))⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) := by
          rw [hb'def, Units.val_mul, hqz]
      _ = (1 + X A') * (1 + Z A') *
            (((lowerUnitOf (Z A'))⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) :=
          congrArg (fun B => B * (((lowerUnitOf (Z A'))⁻¹ : GeneralLinear r F) :
            Matrix (Fin r) (Fin r) F)) (hfac A' hA'V)
      _ = (1 + X A') * ((lowerUnitOf (Z A') : Matrix (Fin r) (Fin r) F) *
            (((lowerUnitOf (Z A'))⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F)) := by
          rw [lowerUnitOf_val, strictLowerPart_eq_self (hZlow A'), mul_assoc]
      _ = 1 + X A' := by rw [Units.mul_inv, mul_one]
  have hb'B : b' ∈ upperTriangularSubgroup r F := by
    refine (mem_upperTriangularSubgroup_iff b').mpr fun i j hij => ?_
    change (b' : Matrix (Fin r) (Fin r) F) i j = 0
    rw [hb'val, Matrix.add_apply, Matrix.one_apply_ne hij.ne', hXup A' i j hij, add_zero]
  have hb'diag : ∀ i, ((dd ^ (2 * n) : (Fin r → F)ˣ) : Fin r → F) i = b' i i := by
    intro i
    rw [hdd2]
    change (1 + diagL (X A')) i = (b' : Matrix (Fin r) (Fin r) F) i i
    rw [hb'val, Pi.add_apply, hdiagL, Matrix.add_apply, Matrix.one_apply_eq, Pi.one_apply]
  have hquy : q (u y) ∈ upperUnipotent r F := by
    have he : q (u y) = (diagonalUnitsGL (dd ^ (2 * n)))⁻¹ * b' := by
      show q ((hf A)⁻¹ * (m * y * m⁻¹) * (lf A)⁻¹) = _
      rw [map_mul, map_mul, map_inv, map_inv, hqh, hql, hb'def, mul_assoc]
    rw [he]
    exact inv_diagonalUnitsGL_mul_mem_upperUnipotent hb'B hb'diag
  have huN : u y ∈ N := hyN hquy
  -- the decomposition `τ u₀ m y = (τ h) (h⁻¹ u₀ h u) (l₁ m)`
  have hhH : hf A ∈ H := hPH _
  have hdecomp : τ * u₀ * m * y = (τ * hf A) * ((hf A)⁻¹ * u₀ * hf A * u y) * (lf A * m) := by
    show τ * u₀ * m * y = (τ * hf A) * ((hf A)⁻¹ * u₀ * hf A *
      ((hf A)⁻¹ * (m * y * m⁻¹) * (lf A)⁻¹)) * (lf A * m)
    group
  have hτ' : q (τ * hf A) ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits F).range := by
    rw [map_mul, hqh]
    exact mul_mem hτ (diagonalUnitsGL_mem_range _)
  have hmidN : (hf A)⁻¹ * u₀ * hf A * u y ∈ N := by
    refine mul_mem ?_ huN
    have := hc.normalizes _ (inv_mem hhH) u₀ hu₀
    rwa [inv_inv] at this
  have hlm : lf A * m ∈ N' := mul_mem (hlNmem _) hm
  rw [hdecomp, kpCellVector_torus_mul_mul hc μ _ hτ' hmidN hlm, hbump1, Complex.ofReal_one,
    one_mul]
  have hβval : (q (lf A * m) : Matrix (Fin r) (Fin r) F) =
      (1 + Z A') * (q m : Matrix (Fin r) (Fin r) F) := by
    rw [map_mul, Units.val_mul, hql, lowerUnitOf_val, strictLowerPart_eq_self (hZlow A')]
  by_cases hτH : τ ∈ H
  · have hτh : τ * hf A ∈ H := mul_mem hτH hhH
    rw [dite_eq_left hτh]
    show (μ ⟨τ * hf A, hτh⟩ : ℂ) * β (q (lf A * m) : Matrix (Fin r) (Fin r) F) =
      (if hτH : τ ∈ H then (μ ⟨τ, hτH⟩ : ℂ) else 0) * (χ dd : ℂ) *
        β ((1 + Z A') * (q m : Matrix (Fin r) (Fin r) F))
    rw [dite_eq_left hτH, hβval,
      show (⟨τ * hf A, hτh⟩ : H) = ⟨τ, hτH⟩ * P' dd from rfl, map_mul, Units.val_mul]
    rfl
  · have hτh : τ * hf A ∉ H := fun h => hτH (by simpa using mul_mem h (inv_mem hhH))
    rw [dite_eq_right hτh]
    show (0 : ℂ) = (if hτH : τ ∈ H then (μ ⟨τ, hτH⟩ : ℂ) else 0) * (χ dd : ℂ) *
        β ((1 + Z A') * (q m : Matrix (Fin r) (Fin r) F))
    rw [dite_eq_right hτH, zero_mul, zero_mul]

include hq hsurj hcen hpow hc hNlift hNloc hlN hlNmem hlNq hH hμ hβ hβc in
/-- **Smoothness of cell vectors.** Near every point `g`, the function `y ↦ Φ(g y)` is a smooth
function of the matrix `q y`. With `C = B · lowerUnitOf(tsupport β)` (closed, since the closed
support `tsupport β` is compact), `Φ` vanishes near `g` if `q g ∉ C`; if `q g ∈ C`, then
`g = τ u m` with `q(τ)` diagonal, `u ∈ N` and `m ∈ N'`, and the slice formula above applies. -/
theorem exists_contDiff_kpCellVector_slice (g : E) :
    ∃ k : Matrix (Fin r) (Fin r) F → ℂ, ContDiff ℝ ∞ k ∧
      ∀ᶠ y in 𝓝 (1 : E), kpCellVector H N N' μ (fun x => β (q x : Matrix (Fin r) (Fin r) F))
        (g * y) = k (q y : Matrix (Fin r) (Fin r) F) := by
  classical
  let K : Set (GeneralLinear r F) := lowerUnitOf '' tsupport β
  have hK : IsCompact K := hβc.isCompact.image continuous_lowerUnitOf
  let C : Set (GeneralLinear r F) := (upperTriangularSubgroup r F : Set (GeneralLinear r F)) * K
  have hC : IsClosed C := upperTriangularSubgroup_isClosed.mul_right_of_isCompact hK
  by_cases hg : q g ∈ C
  · obtain ⟨b, hb, κ, ⟨A, -, rfl⟩, hbk⟩ := hg
    obtain ⟨d, hd⟩ := exists_diagonalUnitsGL_diag hb
    obtain ⟨ũ, hũN, hũq⟩ := hNlift _ (inv_diagonalUnitsGL_mul_mem_upperUnipotent hb hd)
    have hτ : q (g * (lN ⟨lowerUnitOf A, lowerUnitOf_mem A⟩)⁻¹ * ũ⁻¹) ∈
        (GroupScheme.GeneralLinear.diagonalMatrixUnits F).range := by
      rw [map_mul, map_mul, map_inv, map_inv, hlNq, hũq, ← hbk]
      rw [show b * lowerUnitOf A * (lowerUnitOf A)⁻¹ * ((diagonalUnitsGL d)⁻¹ * b)⁻¹ = diagonalUnitsGL d by
        group]
      exact diagonalUnitsGL_mem_range d
    obtain ⟨k, hk, hev⟩ := exists_contDiff_kpCellVector_slice_of_mul_mul hq hsurj hcen hpow hc
      hNloc hlN hlNmem hlNq hH hμ hβ hτ hũN (hlNmem ⟨lowerUnitOf A, lowerUnitOf_mem A⟩)
    refine ⟨k, hk, ?_⟩
    simpa only [inv_mul_cancel_right] using hev
  · refine ⟨0, contDiff_const, ?_⟩
    have hcont : Continuous fun y => q (g * y) := hq.continuous.comp (continuous_const.mul continuous_id)
    have hev : ∀ᶠ y in 𝓝 (1 : E), q (g * y) ∈ Cᶜ :=
      hcont.continuousAt.eventually_mem (by simpa only [mul_one] using hC.isOpen_compl.mem_nhds hg)
    filter_upwards [hev] with y hy
    by_contra hne
    obtain ⟨h, u, l, he, hl⟩ := exists_of_kpCellVector_ne_zero μ _ hc hne
    apply hy
    rw [he, map_mul, map_mul]
    refine ⟨q h * q u, ?_, q l, ?_, rfl⟩
    · obtain ⟨d, hd⟩ := hc.torus h h.2
      refine mul_mem ?_ (upperUnipotent_le_upperTriangular r F (hc.upper u u.2))
      rw [← hd]
      exact diagonalMatrixUnits_mem_upperTriangularSubgroup d
    · exact ⟨(q l : Matrix (Fin r) (Fin r) F), subset_tsupport _ hl,
        lowerUnitOf_val_of_mem (hc.lower l l.2)⟩

end Slice

section CellFactor

open scoped Matrix.Norms.Operator

variable {r : ℕ} {F : Type*} [RCLike F]
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {q : E →* GeneralLinear r F}

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- Cell coordinates on the set of products `H ũ(N) (w⁻¹ ũ(N) w)`, for a lift `ũ` of the upper
unitriangular group and `w` with
`q(w)⁻¹ u q(w)` lower unitriangular for every upper unitriangular `u`. -/
theorem isKPCellData_lift {H : Subgroup E}
    (hHt : ∀ h ∈ H, q h ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits F).range)
    (ũ : upperUnipotent r F →* E) (hũ : ∀ u, q (ũ u) = u)
    (hHN : ∀ h ∈ H, ∀ u ∈ ũ.range, h * u * h⁻¹ ∈ ũ.range) (w : E)
    (hw' : ∀ u ∈ upperUnipotent r F, (q w)⁻¹ * u * q w ∈ lowerUnipotent r F) :
    IsKPCellData q H ũ.range (ũ.range.map (MulAut.conj w⁻¹).toMonoidHom) where
  torus := hHt
  upper := by
    rintro _ ⟨u, rfl⟩
    rw [hũ]
    exact u.2
  lower := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    change q (w⁻¹ * ũ u * w⁻¹⁻¹) ∈ _
    rw [inv_inv, map_mul, map_mul, map_inv, hũ]
    exact hw' _ u.2
  upper_ker := by
    rintro _ ⟨u, rfl⟩ h1
    rw [hũ] at h1
    rw [show u = 1 from Subtype.ext h1, map_one]
  lower_ker := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ h1
    change q (w⁻¹ * ũ u * w⁻¹⁻¹) = 1 at h1
    change w⁻¹ * ũ u * w⁻¹⁻¹ = 1
    rw [inv_inv, map_mul, map_mul, map_inv, hũ] at h1
    have hu : u = 1 := Subtype.ext (by
      rw [show (u : GeneralLinear r F) = q w * ((q w)⁻¹ * u * q w) * (q w)⁻¹ by group, h1]
      simp)
    rw [hu, map_one, inv_inv, mul_one, inv_mul_cancel]
  normalizes := hHN

/-- **Smoothness of local cell factors over `ℝ` and `ℂ`.** Let `q(w)⁻¹ u q(w)` be lower
unitriangular for every upper unitriangular `u`, `q(w) l q(w)⁻¹` upper unitriangular for every
lower unitriangular `l`, and `x ^ (2 n) ∈ H` whenever `q x` is diagonal. For the cell vector `Φ` on
`H ũ(N) (w⁻¹ ũ(N) w)` with a continuous character `μ` of `H` and `φ = β ∘ q`, `β` smooth with compact
support, and all `e`, `g`, the function `y ↦ Φ(e⁻¹ g y w)` is near the identity a smooth function of
the matrix `q y`. -/
theorem exists_contDiff_cellFactor_slice (hq : IsLocalHomeomorph q)
    (hsurj : Function.Surjective q) (hcen : q.ker ≤ Subgroup.center E) {n : ℕ} [NeZero n]
    (hpow : ∀ z ∈ q.ker, z ^ n = 1) {H : Subgroup E}
    (hHt : ∀ h ∈ H, q h ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits F).range)
    (hH : ∀ x : E, q x ∈ (GroupScheme.GeneralLinear.diagonalMatrixUnits F).range →
      x ^ (2 * n) ∈ H)
    (ũ : upperUnipotent r F →* E) (hũ : ∀ u, q (ũ u) = u)
    (hHN : ∀ h ∈ H, ∀ u ∈ ũ.range, h * u * h⁻¹ ∈ ũ.range) (w : E)
    (hw : ∀ l ∈ lowerUnipotent r F, q w * l * (q w)⁻¹ ∈ upperUnipotent r F)
    (hw' : ∀ u ∈ upperUnipotent r F, (q w)⁻¹ * u * q w ∈ lowerUnipotent r F)
    {μ : H →* ℂˣ} (hμ : Continuous μ) {β : Matrix (Fin r) (Fin r) F → ℂ}
    (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β) (e g : E) :
    ∃ k : Matrix (Fin r) (Fin r) F → ℂ, ContDiff ℝ ∞ k ∧
      ∀ᶠ y in 𝓝 (1 : E), kpCellVector H ũ.range (ũ.range.map (MulAut.conj w⁻¹).toMonoidHom) μ
        (fun x => β (q x : Matrix (Fin r) (Fin r) F)) (e⁻¹ * (g * y) * w) =
          k (q y : Matrix (Fin r) (Fin r) F) := by
  have hn : ((n : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hũc : Continuous ũ :=
    Covering.GenuineAutomorphic.continuous_lift_of_isLocalHomeomorph hq
      (powerMapOpenAtOne_upperUnipotent n hn) hcen hpow (upperUnipotent r F).subtype
      continuous_subtype_val ũ hũ
  have hc := isKPCellData_lift hHt ũ hũ hHN w hw'
  -- elements near `1` over upper unitriangular matrices are lifts
  have hNloc : ∀ᶠ x in 𝓝 (1 : E), q x ∈ upperUnipotent r F → x ∈ ũ.range := by
    obtain ⟨V, hVo, hV1, -, -, hinj, -⟩ := exists_lift_nhds hq Filter.univ_mem
    have hpre : ũ ⁻¹' V ∈ 𝓝 (1 : upperUnipotent r F) :=
      hũc.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hVo.mem_nhds hV1)
    obtain ⟨O, hO, hOsub⟩ := (mem_nhds_subtype _ _ _).mp hpre
    have hev : ∀ᶠ x in 𝓝 (1 : E), x ∈ V ∧ q x ∈ O :=
      Filter.inter_mem (hVo.mem_nhds hV1)
        (hq.continuous.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hO))
    filter_upwards [hev] with x hx hxu
    have hmem : ũ ⟨q x, hxu⟩ ∈ V := hOsub hx.2
    exact ⟨⟨q x, hxu⟩, hinj _ hmem _ hx.1 (hũ _)⟩
  -- the lift of the lower unitriangular group
  let lsub : lowerUnipotent r F → upperUnipotent r F := fun l =>
    ⟨q w * l * (q w)⁻¹, hw l l.2⟩
  have hlsub : Continuous lsub :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  let lN : lowerUnipotent r F → E := fun l => w⁻¹ * ũ (lsub l) * w
  have hlN : Continuous lN := (continuous_const.mul (hũc.comp hlsub)).mul continuous_const
  have hlNmem : ∀ l, lN l ∈ ũ.range.map (MulAut.conj w⁻¹).toMonoidHom := fun l =>
    ⟨ũ (lsub l), ⟨_, rfl⟩, by
      change w⁻¹ * ũ (lsub l) * w⁻¹⁻¹ = w⁻¹ * ũ (lsub l) * w
      rw [inv_inv]⟩
  have hlNq : ∀ l, q (lN l) = l := fun l => by
    change q (w⁻¹ * ũ (lsub l) * w) = l
    rw [map_mul, map_mul, map_inv, hũ]
    change (q w)⁻¹ * (q w * l * (q w)⁻¹) * q w = l
    group
  obtain ⟨k₀, hk₀, hev⟩ := exists_contDiff_kpCellVector_slice hq hsurj hcen hpow hc
    (fun u hu => ⟨ũ ⟨u, hu⟩, ⟨_, rfl⟩, hũ _⟩) hNloc hlN hlNmem hlNq hH hμ hβ hβc (e⁻¹ * g * w)
  refine ⟨fun A => k₀ (((q w)⁻¹ : GeneralLinear r F) * A * (q w : Matrix (Fin r) (Fin r) F)),
    hk₀.comp ((contDiff_const.mul contDiff_id).mul contDiff_const), ?_⟩
  have hconj : Tendsto (fun y : E => w⁻¹ * y * w) (𝓝 1) (𝓝 1) := by
    have h : Tendsto (fun y : E => w⁻¹ * y * w) (𝓝 1) (𝓝 (w⁻¹ * 1 * w)) :=
      ((continuous_const.mul continuous_id).mul continuous_const).tendsto 1
    rwa [mul_one, inv_mul_cancel] at h
  filter_upwards [hconj.eventually hev] with y hy
  rw [show e⁻¹ * (g * y) * w = e⁻¹ * g * w * (w⁻¹ * y * w) by group, hy, map_mul, map_mul,
    map_inv, Units.val_mul, Units.val_mul]

end CellFactor

end Langlands.KazhdanPatterson
