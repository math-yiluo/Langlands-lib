import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# The degree of the determinant over a discretely normed field

Let `K` be a normed field whose nonzero norms are `q^{-ord x}` for some `q > 1` and some
function `ord : K → ℤ`, let `R` be a commutative ring and `e : R ≃+* K`. On `GL_n(R)` the
*degree* `detDegree e ord g = ord (e (det g))` is the order of the determinant.

* `ord_mul`, `detDegree_mul`: the order and the degree are additive.
* `eventually_norm_eq`, `isLocallyConstant_detDegree`: the norm is locally constant on `Kˣ`, so
  the degree is locally constant when `e` is continuous.
* `centralScalar`, `scalar_centralScalar`: every central element of `GL_n(R)` (`n > 0`) is the
  scalar matrix of a unique unit (Mathlib's `Matrix.GeneralLinearGroup.center_eq_range_scalar`),
  and `detDegree_central` computes its degree as `n · ord`.
* `isCompact_detDegree_eq_zero`: if the norm-one units of `K` form a compact set and `e⁻¹` is
  continuous, the central elements of degree zero form a compact set.
-/

noncomputable section

open Filter Topology Matrix

namespace Langlands.GeneralLinear

section Norm

variable {K : Type*} [NormedField K] {q : ℝ} (hq : 1 < q) (ord : K → ℤ)
  (hord : ∀ x : K, x ≠ 0 → ‖x‖ = q ^ (-ord x))
include hq

/-- Two integer powers of `q > 1` that are closer than `q^{k₀} (1 - q⁻¹)` are equal. -/
theorem zpow_eq_of_abs_sub_lt {k k₀ : ℤ} (h : |q ^ k - q ^ k₀| < q ^ k₀ * (1 - q⁻¹)) :
    k = k₀ := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hpos : 0 < q ^ k₀ := zpow_pos hq0 k₀
  have hinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  rcases lt_trichotomy k k₀ with hlt | heq | hgt
  · exfalso
    have hle : q ^ k ≤ q ^ (k₀ - 1) := zpow_le_zpow_right₀ hq.le (by omega)
    rw [zpow_sub_one₀ hq0.ne'] at hle
    have : q ^ k₀ * (1 - q⁻¹) ≤ |q ^ k - q ^ k₀| := by
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
      nlinarith
    linarith
  · exact heq
  · exfalso
    have hle : q ^ (k₀ + 1) ≤ q ^ k := zpow_le_zpow_right₀ hq.le (by omega)
    rw [zpow_add_one₀ hq0.ne'] at hle
    have hq1 : 1 - q⁻¹ ≤ q - 1 := by
      have : q⁻¹ * q = 1 := inv_mul_cancel₀ hq0.ne'
      nlinarith
    have : q ^ k₀ * (1 - q⁻¹) ≤ |q ^ k - q ^ k₀| := by
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    linarith

include hord

/-- The order is determined by the norm. -/
theorem ord_eq_of_norm_eq {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : ‖x‖ = ‖y‖) :
    ord x = ord y := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  rw [hord x hx, hord y hy] at h
  have := zpow_right_injective₀ hq0 hq.ne' h
  omega

/-- The order is additive. -/
theorem ord_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : ord (x * y) = ord x + ord y := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have h := norm_mul x y
  rw [hord _ (mul_ne_zero hx hy), hord x hx, hord y hy, ← zpow_add₀ hq0.ne'] at h
  have := zpow_right_injective₀ hq0 hq.ne' h
  omega

/-- The norm is locally constant on the nonzero elements. -/
theorem eventually_norm_eq {x : K} (hx : x ≠ 0) : ∀ᶠ y in 𝓝 x, ‖y‖ = ‖x‖ := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hε : 0 < ‖x‖ * (1 - q⁻¹) := mul_pos hxpos (by linarith)
  have hev : ∀ᶠ y in 𝓝 x, dist ‖y‖ ‖x‖ < ‖x‖ * (1 - q⁻¹) :=
    ((continuous_norm (E := K)).tendsto x).eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hev] with y hy
  rw [Real.dist_eq] at hy
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_sub, abs_neg, abs_of_pos hxpos] at hy
    have : ‖x‖ * (1 - q⁻¹) < ‖x‖ := by nlinarith [mul_pos hxpos (inv_pos.mpr hq0)]
    linarith
  rw [hord y hy0, hord x hx] at hy ⊢
  rw [zpow_eq_of_abs_sub_lt hq hy]

end Norm

section DetDegree

variable {K : Type*} [NormedField K] {q : ℝ} (hq : 1 < q) (ord : K → ℤ)
  (hord : ∀ x : K, x ≠ 0 → ‖x‖ = q ^ (-ord x))
variable {R : Type*} [CommRing R] (e : R ≃+* K) {n : ℕ}

/-- The degree `ord (e (det g))` of an element of `GL_n(R)`. -/
def detDegree (g : Matrix.GeneralLinearGroup (Fin n) R) : ℤ :=
  ord (e (Matrix.GeneralLinearGroup.det g : R))

theorem e_unit_ne_zero (u : Rˣ) : e (u : R) ≠ 0 := by
  have : Nontrivial R := e.toEquiv.nontrivial
  exact fun h => u.ne_zero ((map_eq_zero_iff e e.injective).mp h)

theorem e_det_ne_zero (g : Matrix.GeneralLinearGroup (Fin n) R) : e (Matrix.GeneralLinearGroup.det g : R) ≠ 0 := by
  have : Nontrivial R := e.toEquiv.nontrivial
  exact fun h => (Matrix.GeneralLinearGroup.det g).ne_zero
    ((map_eq_zero_iff e e.injective).mp h)

include hq hord

omit hq in
/-- The norm of `e (det g)` is `q^{-detDegree g}`. -/
theorem norm_det_eq_zpow (g : Matrix.GeneralLinearGroup (Fin n) R) :
    ‖e (Matrix.GeneralLinearGroup.det g : R)‖ = q ^ (-detDegree ord e g) :=
  hord _ (e_det_ne_zero e g)

/-- The degree is additive. -/
theorem detDegree_mul (g g' : Matrix.GeneralLinearGroup (Fin n) R) :
    detDegree ord e (g * g') = detDegree ord e g + detDegree ord e g' := by
  unfold detDegree
  rw [map_mul, Units.val_mul, map_mul]
  exact ord_mul hq ord hord (e_det_ne_zero e g) (e_det_ne_zero e g')

theorem detDegree_one : detDegree ord e (1 : Matrix.GeneralLinearGroup (Fin n) R) = 0 := by
  have h := detDegree_mul hq ord hord e (1 : Matrix.GeneralLinearGroup (Fin n) R) 1
  rw [mul_one] at h
  linarith

/-- The degree is invariant under entrywise application of a ring endomorphism that preserves
`‖e ·‖`. -/
theorem detDegree_map (θ : R →+* R) (hθ : ∀ a, ‖e (θ a)‖ = ‖e a‖)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    detDegree ord e (Matrix.GeneralLinearGroup.map θ g) = detDegree ord e g := by
  unfold detDegree
  rw [Matrix.GeneralLinearGroup.map_det]
  exact ord_eq_of_norm_eq hq ord hord (e_unit_ne_zero e _) (e_det_ne_zero e g) (hθ _)

/-- The degree of a scalar matrix. -/
theorem detDegree_scalar (a : Rˣ) :
    detDegree ord e (Matrix.GeneralLinearGroup.scalar (Fin n) a) = n * ord (e a) := by
  unfold detDegree
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_pow_eq_pow_val, map_pow]
  have : Nontrivial R := e.toEquiv.nontrivial
  have hne : e (a : R) ≠ 0 := fun h => a.ne_zero ((map_eq_zero_iff e e.injective).mp h)
  induction n with
  | zero =>
    have h1 := ord_mul hq ord hord (one_ne_zero (α := K)) (one_ne_zero (α := K))
    rw [mul_one] at h1
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ m ih =>
    rw [pow_succ, ord_mul hq ord hord (pow_ne_zero _ hne) hne, ih]
    push_cast
    ring

variable [TopologicalSpace R] [IsTopologicalRing R] (he : Continuous e)
include he

/-- The degree is locally constant. -/
theorem isLocallyConstant_detDegree :
    IsLocallyConstant (detDegree ord e : Matrix.GeneralLinearGroup (Fin n) R → ℤ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hc : Continuous fun g : Matrix.GeneralLinearGroup (Fin n) R => e (Matrix.GeneralLinearGroup.det g : R) := by
    have : Continuous fun g : Matrix.GeneralLinearGroup (Fin n) R => (g : Matrix (Fin n) (Fin n) R).det :=
      Units.continuous_val.matrix_det
    exact he.comp this
  have hev := hc.continuousAt.eventually (eventually_norm_eq hq ord hord (e_det_ne_zero e g))
  filter_upwards [hev] with g' hg'
  exact ord_eq_of_norm_eq hq ord hord (e_det_ne_zero e g') (e_det_ne_zero e g) hg'

end DetDegree

section Center

variable {R : Type*} [CommRing R] {n : ℕ}

theorem scalar_injective (hn : 0 < n) :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin n) : Rˣ → Matrix.GeneralLinearGroup (Fin n) R) := by
  intro a b h
  apply Units.ext
  have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) R => (g : Matrix (Fin n) (Fin n) R) ⟨0, hn⟩ ⟨0, hn⟩) h
  simpa [Matrix.GeneralLinearGroup.scalar] using this

/-- The unit whose scalar matrix is a given central element. -/
def centralScalar (hn : 0 < n) : Subgroup.center (Matrix.GeneralLinearGroup (Fin n) R) →* Rˣ :=
  (MonoidHom.ofInjective (scalar_injective (R := R) hn)).symm.toMonoidHom.comp
    (MulEquiv.subgroupCongr Matrix.GeneralLinearGroup.center_eq_range_scalar).toMonoidHom

theorem scalar_centralScalar (hn : 0 < n) (z : Subgroup.center (Matrix.GeneralLinearGroup (Fin n) R)) :
    Matrix.GeneralLinearGroup.scalar (Fin n) (centralScalar hn z) = z := by
  unfold centralScalar
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom,
    MonoidHom.apply_ofInjective_symm]
  rfl

theorem centralScalar_scalar (hn : 0 < n) (a : Rˣ) (ha : Matrix.GeneralLinearGroup.scalar (Fin n) a ∈
    Subgroup.center (Matrix.GeneralLinearGroup (Fin n) R)) :
    centralScalar hn ⟨_, ha⟩ = a :=
  scalar_injective hn (scalar_centralScalar hn ⟨_, ha⟩)

variable {K : Type*} [NormedField K] {q : ℝ} (hq : 1 < q) (ord : K → ℤ)
  (hord : ∀ x : K, x ≠ 0 → ‖x‖ = q ^ (-ord x)) (e : R ≃+* K)
include hq hord

/-- The degree of a central element is `n` times the order of its scalar. -/
theorem detDegree_central (hn : 0 < n) (z : Subgroup.center (Matrix.GeneralLinearGroup (Fin n) R)) :
    detDegree ord e (z : Matrix.GeneralLinearGroup (Fin n) R) = n * ord (e (centralScalar hn z)) := by
  conv_lhs => rw [← scalar_centralScalar hn z]
  exact detDegree_scalar hq ord hord e _

end Center

section Compact

variable {K : Type*} [NormedField K] {q : ℝ} (hq : 1 < q) (ord : K → ℤ)
  (hord : ∀ x : K, x ≠ 0 → ‖x‖ = q ^ (-ord x))
variable {R : Type*} [CommRing R] [TopologicalSpace R] (e : R ≃+* K)
  {n : ℕ}
include hq hord

/-- The scalar matrix of `e⁻¹ x`, as a central element. -/
def centralOfUnit (x : Kˣ) : Subgroup.center (Matrix.GeneralLinearGroup (Fin n) R) :=
  ⟨Matrix.GeneralLinearGroup.scalar (Fin n) (Units.map e.symm.toRingHom.toMonoidHom x), by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨_, rfl⟩⟩

omit hq hord in
theorem continuous_centralOfUnit (he' : Continuous e.symm) :
    Continuous (centralOfUnit (n := n) e) := by
  apply Continuous.subtype_mk
  rw [Units.continuous_iff]
  constructor
  · have h : (fun x : Kˣ => ((Matrix.GeneralLinearGroup.scalar (Fin n)
        (Units.map e.symm.toRingHom.toMonoidHom x) : Matrix.GeneralLinearGroup (Fin n) R) :
          Matrix (Fin n) (Fin n) R)) =
        fun x : Kˣ => Matrix.diagonal (fun _ : Fin n => e.symm (x : K)) := by
      funext x
      simp [Matrix.GeneralLinearGroup.scalar]
    change Continuous (fun x : Kˣ => ((Matrix.GeneralLinearGroup.scalar (Fin n)
        (Units.map e.symm.toRingHom.toMonoidHom x) : Matrix.GeneralLinearGroup (Fin n) R) :
          Matrix (Fin n) (Fin n) R))
    rw [h]
    exact Continuous.matrix_diagonal (continuous_pi fun _ => he'.comp Units.continuous_val)
  · have h : (fun x : Kˣ => ((((Matrix.GeneralLinearGroup.scalar (Fin n)
        (Units.map e.symm.toRingHom.toMonoidHom x) : Matrix.GeneralLinearGroup (Fin n) R))⁻¹ :
          Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)) =
        fun x : Kˣ => Matrix.diagonal (fun _ : Fin n => e.symm ((x⁻¹ : Kˣ) : K)) := by
      funext x
      rw [← map_inv, ← map_inv]
      simp [Matrix.GeneralLinearGroup.scalar]
    rw [h]
    exact Continuous.matrix_diagonal
      (continuous_pi fun _ => he'.comp Units.continuous_coe_inv)

/-- **Compactness of the degree-zero centre.** -/
theorem isCompact_detDegree_eq_zero (hn : 0 < n) (he' : Continuous e.symm)
    (hcpt : IsCompact {x : Kˣ | ‖(x : K)‖ = 1}) :
    IsCompact {z : Subgroup.center (Matrix.GeneralLinearGroup (Fin n) R) |
      detDegree ord e (z : Matrix.GeneralLinearGroup (Fin n) R) = 0} := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have : Nontrivial R := e.toEquiv.nontrivial
  have himg : {z : Subgroup.center (Matrix.GeneralLinearGroup (Fin n) R) |
      detDegree ord e (z : Matrix.GeneralLinearGroup (Fin n) R) = 0} =
      centralOfUnit e '' {x : Kˣ | ‖(x : K)‖ = 1} := by
    ext z
    constructor
    · intro hz
      refine ⟨Units.map e.toRingHom.toMonoidHom (centralScalar hn z), ?_, ?_⟩
      · change ‖e (centralScalar hn z : R)‖ = 1
        have hd := detDegree_central hq ord hord e hn z
        rw [show detDegree ord e (z : Matrix.GeneralLinearGroup (Fin n) R) = 0 from hz] at hd
        have hord0 : ord (e (centralScalar hn z : R)) = 0 := by
          have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
          rcases mul_eq_zero.mp hd.symm with h | h
          · exact absurd h hn'
          · exact h
        rw [hord _ (fun h => (centralScalar hn z).ne_zero
          ((map_eq_zero_iff e e.injective).mp h)), hord0, neg_zero, zpow_zero]
      · apply Subtype.ext
        change Matrix.GeneralLinearGroup.scalar (Fin n) _ = _
        rw [← scalar_centralScalar hn z]
        congr 1
        apply Units.ext
        simp
    · rintro ⟨x, hx, rfl⟩
      change detDegree ord e (Matrix.GeneralLinearGroup.scalar (Fin n) _) = 0
      rw [detDegree_scalar hq ord hord e]
      have hx0 : (x : K) ≠ 0 := x.ne_zero
      have hox : ord (x : K) = 0 := by
        have h := hord _ hx0
        rw [hx] at h
        have := zpow_right_injective₀ hq0 hq.ne' (h.symm.trans (zpow_zero q).symm)
        omega
      simp [hox]
  rw [himg]
  exact hcpt.image (continuous_centralOfUnit e he')

end Compact

end Langlands.GeneralLinear
