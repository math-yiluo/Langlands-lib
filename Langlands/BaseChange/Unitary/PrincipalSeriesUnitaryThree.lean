import Langlands.BaseChange.Unitary.PrincipalSeriesMiddleStep
import Langlands.BaseChange.Unitary.PrincipalSeriesHeisenbergShell

/-!
# The unitary group in three variables and its Heisenberg coordinates

Matrices of `GL₃` (upper unipotent `upperThree`, the Weyl element `swapThree`, diagonal
`diagThree`, the torus `torusThree`), the unitary group `unitaryThree c` of the antidiagonal
Hermitian form, and the Iwasawa factorization of `w⁻¹ n(a, b)`. For an unramified quadratic
extension given by an `UnramifiedFixedFieldParameter`, the Heisenberg coordinates
`heisElement a t` of the upper unipotent radical, their group law, the coroot, the levels in
terms of the order of the corner entry, and the Iwasawa decomposition
`w⁻¹ e(a, t) = U h(y) k` (`exists_swap_inv_mul_heisElement`).
-/

set_option autoImplicit false

open Matrix ValuativeRel

namespace Langlands.GeneralLinear

noncomputable section

section UnitaryThree

variable {R : Type*} [CommRing R]

/-- The upper unipotent matrix `!![1, a, b; 0, 1, d; 0, 0, 1]`. -/
def upperThree (a b d : R) : GL (Fin 3) R :=
  ⟨!![1, a, b; 0, 1, d; 0, 0, 1], !![1, -a, a * d - b; 0, 1, -d; 0, 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]; ring,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]; ring⟩

theorem upperThree_val (a b d : R) :
    (upperThree a b d).val = !![1, a, b; 0, 1, d; 0, 0, 1] := rfl

theorem upperThree_inv_val (a b d : R) :
    ((upperThree a b d)⁻¹ : GL (Fin 3) R).val = !![1, -a, a * d - b; 0, 1, -d; 0, 0, 1] := rfl

theorem upperThree_mul (a b d a' b' d' : R) :
    upperThree a b d * upperThree a' b' d' = upperThree (a + a') (b + b' + a * d') (d + d') := by
  apply Units.ext
  rw [Units.val_mul, upperThree_val, upperThree_val, upperThree_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> ring

theorem upperThree_zero : upperThree (0 : R) 0 0 = 1 := by
  apply Units.ext
  rw [upperThree_val, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Weyl element of `GL₃`: the permutation matrix of `swap 0 2`. -/
def swapThree : GL (Fin 3) R := permutation 3 R (Equiv.swap 0 2)

theorem swapThree_val : (swapThree : GL (Fin 3) R).val = !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
  ext i j
  change permutation 3 R (Equiv.swap 0 2) i j = _
  rw [permutation_entry]
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

theorem swapThree_inv : (swapThree : GL (Fin 3) R)⁻¹ = swapThree := by
  rw [swapThree, permutation_inv, Equiv.swap_inv]

/-- The diagonal matrix `diag(x, y, z)` of units. -/
def diagThree (x y z : Rˣ) : GL (Fin 3) R :=
  ⟨!![(x : R), 0, 0; 0, (y : R), 0; 0, 0, (z : R)],
    !![((x⁻¹ : Rˣ) : R), 0, 0; 0, ((y⁻¹ : Rˣ) : R), 0; 0, 0, ((z⁻¹ : Rˣ) : R)],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]⟩

theorem diagThree_val (x y z : Rˣ) :
    (diagThree x y z).val = !![(x : R), 0, 0; 0, (y : R), 0; 0, 0, (z : R)] := rfl

theorem diagThree_inv_val (x y z : Rˣ) :
    ((diagThree x y z)⁻¹ : GL (Fin 3) R).val =
      !![((x⁻¹ : Rˣ) : R), 0, 0; 0, ((y⁻¹ : Rˣ) : R), 0; 0, 0, ((z⁻¹ : Rˣ) : R)] := rfl

theorem diagThree_mul (x y z x' y' z' : Rˣ) :
    diagThree x y z * diagThree x' y' z' = diagThree (x * x') (y * y') (z * z') := by
  apply Units.ext
  rw [Units.val_mul, diagThree_val, diagThree_val, diagThree_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]

theorem diagThree_one : diagThree (1 : Rˣ) 1 1 = 1 := by
  apply Units.ext
  rw [diagThree_val, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem diagThree_isDiag (x y z : Rˣ) : (diagThree x y z).val.IsDiag := by
  intro i j hij
  rw [diagThree_val]
  fin_cases i <;> fin_cases j <;> simp_all

/-- The torus `x ↦ diag(x, 1, x⁻¹)` of `GL₃`. -/
def torusThree : Rˣ →* GL (Fin 3) R where
  toFun x := diagThree x 1 x⁻¹
  map_one' := by rw [inv_one, diagThree_one]
  map_mul' x y := by rw [diagThree_mul, mul_one, _root_.mul_inv_rev, mul_comm y⁻¹]

theorem torusThree_apply (x : Rˣ) : torusThree x = diagThree x 1 x⁻¹ := rfl

theorem torusThree_isDiag (x : Rˣ) : (torusThree x).val.IsDiag := diagThree_isDiag _ _ _

theorem upperThree_mem_upperUnipotent (a b d : R) :
    upperThree a b d ∈ upperUnipotent 3 R := by
  rw [mem_upperUnipotent_iff]
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · rw [upperThree_val]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
  · rw [upperThree_val]
    fin_cases i <;> simp

/-- The Weyl element conjugates `!![1, a, b; 0, 1, d; 0, 0, 1]` to the lower unipotent
`!![1, 0, 0; d, 1, 0; b, a, 1]`. -/
theorem swapThree_conj_upperThree_val (a b d : R) :
    (swapThree⁻¹ * upperThree a b d * swapThree : GL (Fin 3) R).val =
      !![1, 0, 0; d, 1, 0; b, a, 1] := by
  rw [swapThree_inv, Units.val_mul, Units.val_mul, swapThree_val, upperThree_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]

theorem swapThree_conj_upperThree_mem_lowerUnipotent (a b d : R) :
    swapThree⁻¹ * upperThree a b d * swapThree ∈ lowerUnipotent 3 R := by
  rw [mem_lowerUnipotent_iff]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change (swapThree⁻¹ * upperThree a b d * swapThree : GL (Fin 3) R).val i j = 0
    rw [swapThree_conj_upperThree_val]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
  · change (swapThree⁻¹ * upperThree a b d * swapThree : GL (Fin 3) R).val i i = 1
    rw [swapThree_conj_upperThree_val]
    fin_cases i <;> simp

/-- Conjugation by `diag(x, 1, x⁻¹)`. -/
theorem torusThree_conj_upperThree (x : Rˣ) (a b d : R) :
    torusThree x * upperThree a b d * (torusThree x)⁻¹ =
      upperThree ((x : R) * a) ((x : R) ^ 2 * b) ((x : R) * d) := by
  apply Units.ext
  rw [← map_inv, Units.val_mul, Units.val_mul, torusThree_apply, torusThree_apply,
    diagThree_val, diagThree_val, upperThree_val, upperThree_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> ring

/-- The Weyl element inverts the torus. -/
theorem swapThree_inv_conj_torusThree (x : Rˣ) :
    swapThree⁻¹ * torusThree x * swapThree = (torusThree x)⁻¹ := by
  apply Units.ext
  rw [swapThree_inv, ← map_inv, Units.val_mul, Units.val_mul, swapThree_val, torusThree_apply,
    torusThree_apply, diagThree_val, diagThree_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]

/-- The Iwasawa factorization of `w⁻¹ n(a, b)` in `GL₃`, for `b ≠ 0` and `b' ≠ 0` with
`b + b' = -a a'`:
`w⁻¹ !![1, a, b; 0, 1, -a'; 0, 0, 1] = n(a/b', 1/b) · diag(b'⁻¹, -b'/b, b) · w⁻¹ n(a/b, 1/b) w`,
where `n(x, y)` has corner entries `x`, `y` and `-a'/b`, resp. `-a'/b'`. -/
theorem swapThree_inv_mul_upperThree {K : Type*} [Field K] {a a' b b' : K} (hb : b ≠ 0)
    (hb' : b' ≠ 0) (hab : b + b' = -(a * a')) :
    swapThree⁻¹ * upperThree a b (-a') =
      upperThree (a / b') (1 / b) (-(a' / b)) *
        diagThree (Units.mk0 b' hb')⁻¹ (Units.mk0 (-(b' / b)) (neg_ne_zero.mpr
          (div_ne_zero hb' hb))) (Units.mk0 b hb) *
        (swapThree⁻¹ * upperThree (a / b) (1 / b) (-(a' / b')) * swapThree) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, swapThree_conj_upperThree_val, swapThree_inv,
    swapThree_val, upperThree_val, upperThree_val, diagThree_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> field_simp <;>
    first | ring1 | linear_combination hab | linear_combination -hab

/-- The unitary group of the antidiagonal Hermitian form in `GL₃`: the matrices fixed by
`revTwist c`. -/
def unitaryThree (c : R ≃+* R) : Subgroup (GL (Fin 3) R) where
  carrier := {A | revTwist c A = A}
  mul_mem' {a b} ha hb := by
    change revTwist c (a * b) = a * b
    rw [map_mul, show revTwist c a = a from ha, show revTwist c b = b from hb]
  one_mem' := map_one (revTwist c)
  inv_mem' {a} ha := by
    change revTwist c a⁻¹ = a⁻¹
    rw [map_inv, show revTwist c a = a from ha]

theorem mem_unitaryThree (c : R ≃+* R) (A : GL (Fin 3) R) :
    A ∈ unitaryThree c ↔ revTwist c A = A := Iff.rfl

/-- `!![1, a, b; 0, 1, -c(a); 0, 0, 1]` is unitary when `b + c(b) = -a c(a)`. -/
theorem upperThree_mem_unitaryThree (c : R ≃+* R) (hc : ∀ x, c (c x) = x) {a b : R}
    (hb : b + c b = -(a * c a)) : upperThree a b (-c a) ∈ unitaryThree c := by
  rw [mem_unitaryThree]
  apply Units.ext
  ext i j
  rw [revTwist_entry, upperThree_inv_val, upperThree_val]
  fin_cases i <;> fin_cases j <;> simp [Fin.rev, hc]
  linear_combination -hb

/-- The Weyl element of `GL₃` is unitary. -/
theorem swapThree_mem_unitaryThree (c : R ≃+* R) : swapThree ∈ unitaryThree c := by
  rw [mem_unitaryThree]
  apply Units.ext
  ext i j
  rw [revTwist_entry, swapThree_inv, swapThree_val]
  fin_cases i <;> fin_cases j <;> simp [Fin.rev]

/-- The Weyl element as an element of `unitaryThree c`. -/
def unitaryThreeSwap (c : R ≃+* R) : unitaryThree c := ⟨swapThree, swapThree_mem_unitaryThree c⟩

theorem unitaryThreeSwap_coe (c : R ≃+* R) :
    (unitaryThreeSwap c : GL (Fin 3) R) = swapThree := rfl

/-- `diag(x, y, z)` is unitary when `x = c(z)⁻¹`, `y = c(y)⁻¹` and `z = c(x)⁻¹`. -/
theorem diagThree_mem_unitaryThree {K : Type*} [Field K] (c : K ≃+* K) {x y z : Kˣ}
    (hx : (c (z : K))⁻¹ = x) (hy : (c (y : K))⁻¹ = y) (hz : (c (x : K))⁻¹ = z) :
    diagThree x y z ∈ unitaryThree c := by
  rw [mem_unitaryThree]
  apply Units.ext
  ext i j
  rw [revTwist_entry, diagThree_inv_val, diagThree_val]
  fin_cases i <;> fin_cases j <;> simp [Fin.rev, hx, hy, hz]

/-- `diag(x, 1, x⁻¹)` is unitary when `c(x) = x`. -/
theorem torusThree_mem_unitaryThree {K : Type*} [Field K] (c : K ≃+* K) {x : Kˣ}
    (hx : c (x : K) = x) : torusThree x ∈ unitaryThree c := by
  rw [torusThree_apply]
  apply diagThree_mem_unitaryThree c
  · rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_inv]
  · simp
  · rw [hx, Units.val_inv_eq_inv_val]

theorem upperThree_mem_integralMatrices {K : Type*} [Field K] [ValuativeRel K] {a b d : K}
    (ha : a ∈ (valuation K).integer) (hb : b ∈ (valuation K).integer)
    (hd : d ∈ (valuation K).integer) :
    upperThree a b d ∈ BaseChange.Unitary.integralMatrices K 3 := by
  rw [BaseChange.Unitary.mem_integralMatrices_iff]
  have had : a * d - b ∈ (valuation K).integer :=
    Subring.sub_mem _ (Subring.mul_mem _ ha hd) hb
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [upperThree_val]
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hd]
  · rw [upperThree_inv_val]
    fin_cases i <;> fin_cases j <;> simp [ha, hd, had]

theorem diagThree_mem_integralMatrices {K : Type*} [Field K] [ValuativeRel K] {x y z : Kˣ}
    (hx : (x : K) ∈ (valuation K).integer) (hx' : (x : K)⁻¹ ∈ (valuation K).integer)
    (hy : (y : K) ∈ (valuation K).integer) (hy' : (y : K)⁻¹ ∈ (valuation K).integer)
    (hz : (z : K) ∈ (valuation K).integer) (hz' : (z : K)⁻¹ ∈ (valuation K).integer) :
    diagThree x y z ∈ BaseChange.Unitary.integralMatrices K 3 := by
  rw [BaseChange.Unitary.mem_integralMatrices_iff]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [diagThree_val]
    fin_cases i <;> fin_cases j <;> simp [hx, hy, hz]
  · rw [diagThree_inv_val]
    fin_cases i <;> fin_cases j <;> simp [hx', hy', hz']

theorem swapThree_mem_integralMatrices {K : Type*} [Field K] [ValuativeRel K] :
    (swapThree : GL (Fin 3) K) ∈ BaseChange.Unitary.integralMatrices K 3 := by
  rw [BaseChange.Unitary.mem_integralMatrices_iff]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [swapThree_val]
    fin_cases i <;> fin_cases j <;> simp
  · rw [swapThree_inv, swapThree_val]
    fin_cases i <;> fin_cases j <;> simp

end UnitaryThree

section BlockThree

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The block embedding of the `GL₃` Weyl element on three coordinates is the permutation
matrix of the transposition of the outer two. -/
theorem blockEmbed_swapThree (ι : Fin 3 ↪ Fin n) :
    blockEmbed ι (swapThree : GL (Fin 3) R) = permutation n R (Equiv.swap (ι 0) (ι 2)) := by
  apply Units.ext
  ext i j
  rw [permutation_entry]
  have h01 : ι 0 ≠ ι 1 := ι.injective.ne (by decide)
  have h02 : ι 0 ≠ ι 2 := ι.injective.ne (by decide)
  have h12 : ι 1 ≠ ι 2 := ι.injective.ne (by decide)
  have hrange : ∀ k : Fin n, k ∉ Set.range ι → k ≠ ι 0 ∧ k ≠ ι 2 := by
    intro k hk
    exact ⟨fun e => hk ⟨0, e.symm⟩, fun e => hk ⟨2, e.symm⟩⟩
  by_cases hi : i ∈ Set.range ι
  · by_cases hj : j ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [blockEmbed_apply_range, swapThree_val]
      fin_cases a <;> fin_cases b <;>
        simp [Equiv.swap_apply_of_ne_of_ne h01.symm h12, h01, h02, h12, h01.symm, h02.symm,
          h12.symm]
    · have hij : i ≠ j := fun e' => hj (e' ▸ hi)
      obtain ⟨hj0, hj2⟩ := hrange j hj
      rw [blockEmbed_apply_right _ _ i hj, Equiv.swap_apply_of_ne_of_ne hj0 hj2,
        one_apply_ne hij]
      simp [Ne.symm hij]
  · obtain ⟨hi0, hi2⟩ := hrange i hi
    rw [blockEmbed_apply_left _ _ hi j]
    by_cases hij : i = j
    · subst hij
      rw [one_apply_eq, Equiv.swap_apply_of_ne_of_ne hi0 hi2]
      simp
    · rw [one_apply_ne hij]
      have : Equiv.swap (ι 0) (ι 2) j ≠ i := by
        intro e'
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hi0 hi2] at e'
        exact hij e'.symm
      simp [this]

end BlockThree

end

end Langlands.GeneralLinear

namespace Langlands.BaseChange.Unitary

noncomputable section

open GeneralLinear

/-- A `FixedFieldParameter` for an unramified quadratic extension `B/L`: the conjugation `c`
is an involution preserving the order of `B`, the embedding `ι : L → B` preserves orders, `B`
contains an integral element `β` of trace `β + c(β) = 1`, and the residue field of `B` has
`q_L²` elements. -/
structure UnramifiedFixedFieldParameter (B : Type*) [Field B] [ValuativeRel B]
    [TopologicalSpace B] [IsNonarchimedeanLocalField B] (c : B ≃+* B) (L : Type*) [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    extends FixedFieldParameter B c L where
  conj_conj (x : B) : c (c x) = x
  ord_conj (x : B) : FML.ord B (c x) = FML.ord B x
  ord_embed (t : L) : FML.ord B (embed t) = FML.ord L t
  /-- An integral element of trace one (one may take `1/2` in odd residue characteristic). -/
  traceOne : B
  traceOne_add_conj : traceOne + c traceOne = 1
  traceOne_mem_integer : traceOne ∈ (valuation B).integer
  residueCardinality_eq :
    LocalField.residueCardinality B = LocalField.residueCardinality L ^ 2

namespace UnramifiedFixedFieldParameter

section Order

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem ord_eq_zero_of_mem_integer {x : K} (hx0 : x ≠ 0) (hx : x ∈ (valuation K).integer)
    (hx' : x⁻¹ ∈ (valuation K).integer) : FML.ord K x = 0 := by
  have h1 := (FML.ord_nonneg_iff_mem_integer K x).mpr hx
  have h2 := (FML.ord_nonneg_iff_mem_integer K x⁻¹).mpr hx'
  rw [AddValuation.map_inv] at h2
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff K).mpr hx0)
  rw [← hm] at h1 h2 ⊢
  norm_cast at h1 h2 ⊢
  omega

theorem mem_integer_of_ord_eq_zero {x : K} (hx : FML.ord K x = 0) :
    x ∈ (valuation K).integer ∧ x⁻¹ ∈ (valuation K).integer := by
  refine ⟨(FML.ord_nonneg_iff_mem_integer K x).mp hx.ge,
    (FML.ord_nonneg_iff_mem_integer K x⁻¹).mp ?_⟩
  rw [AddValuation.map_inv, hx, neg_zero]

theorem neg_half_le_iff (k : ℕ) (o : WithTop ℤ) :
    ((-((k / 2 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ o ↔ ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ o + o := by
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe o =>
    norm_cast
    omega

end Order

variable {B : Type*} [Field B] [ValuativeRel B] [TopologicalSpace B] [IsNonarchimedeanLocalField B]
  {c : B ≃+* B} {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] (P : UnramifiedFixedFieldParameter B c L)

theorem ord_skew : FML.ord B P.skew = 0 :=
  ord_eq_zero_of_mem_integer P.skew_ne_zero P.skew_mem_integer P.skew_inv_mem_integer

theorem ord_root (t : L) : FML.ord B (P.root t) = FML.ord L t := by
  rw [FixedFieldParameter.root, FML.ord_mul, P.ord_embed, P.ord_skew, add_zero]

theorem root_coord {x : B} (hx : c x = -x) : P.root (P.coord x) = x := by
  have hfix : c (x * P.skew⁻¹) = x * P.skew⁻¹ := by
    rw [map_mul, map_inv₀, hx, P.conj_skew, inv_neg, neg_mul_neg]
  rw [FixedFieldParameter.root, FixedFieldParameter.coord, P.embed_retract _ hfix,
    inv_mul_cancel_right₀ P.skew_ne_zero]

theorem ord_coord {x : B} (hx : c x = -x) : FML.ord L (P.coord x) = FML.ord B x := by
  rw [← P.ord_root, P.root_coord hx]

theorem ord_traceOne_nonneg : 0 ≤ FML.ord B P.traceOne :=
  (FML.ord_nonneg_iff_mem_integer B _).mpr P.traceOne_mem_integer

include P in
theorem ord_mul_conj (a : B) : FML.ord B (a * c a) = FML.ord B a + FML.ord B a := by
  rw [FML.ord_mul, P.ord_conj]

/-- The corner entry `b = -a c(a) β + ι(t) δ` of the Heisenberg element with coordinates
`(a, t)`. -/
def heisCorner (a : B) (t : L) : B := -(a * c a) * P.traceOne + P.root t

theorem heisCorner_add_conj (a : B) (t : L) :
    P.heisCorner a t + c (P.heisCorner a t) = -(a * c a) := by
  simp only [heisCorner, map_add, map_mul, map_neg, P.conj_conj, P.conj_root]
  linear_combination (-(a * c a)) * P.traceOne_add_conj

theorem ord_heisCorner (a : B) (t : L) :
    FML.ord B (P.heisCorner a t) = min (FML.ord B a + FML.ord B a) (FML.ord L t) := by
  set b := P.heisCorner a t with hb
  have h1 : FML.ord B b ≤ FML.ord B a + FML.ord B a := by
    rw [← P.ord_mul_conj, ← FML.ord_neg B (a * c a), ← P.heisCorner_add_conj a t, ← hb]
    exact (le_min le_rfl (P.ord_conj b).ge).trans (FML.ord_add B _ _)
  have h2 : FML.ord B b ≤ FML.ord L t := by
    have he : P.root t = b + a * c a * P.traceOne := by rw [hb, heisCorner]; ring
    rw [← P.ord_root, he]
    refine (le_min le_rfl ?_).trans (FML.ord_add B _ _)
    rw [FML.ord_mul, P.ord_mul_conj]
    exact h1.trans (le_add_of_nonneg_right P.ord_traceOne_nonneg)
  refine le_antisymm (le_min h1 h2) ?_
  rw [hb, heisCorner]
  refine le_trans ?_ (FML.ord_add B _ _)
  rw [FML.ord_mul, FML.ord_neg, P.ord_mul_conj, P.ord_root]
  exact min_le_min_right _ (le_add_of_nonneg_right P.ord_traceOne_nonneg)

theorem mem_level_iff (k : ℕ) (a : B) (t : L) :
    (a, t) ∈ HeisenbergShell.level B L k ↔
      ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ FML.ord B (P.heisCorner a t) := by
  rw [HeisenbergShell.mem_level, P.ord_heisCorner, le_min_iff, neg_half_le_iff]

/-- The cocycle `τ(a, a') = coord(a' c(a) β - c(a' c(a) β))` of the Heisenberg group law. -/
def tau (a a' : B) : L :=
  P.coord (a' * c a * P.traceOne - c (a' * c a * P.traceOne))

include P in
theorem conj_sub_conj (x : B) : c (x - c x) = -(x - c x) := by
  rw [map_sub, P.conj_conj, neg_sub]

theorem root_tau (a a' : B) :
    P.root (P.tau a a') = a' * c a * P.traceOne - c (a' * c a * P.traceOne) :=
  P.root_coord (P.conj_sub_conj _)

theorem ord_le_tau (a a' : B) : FML.ord B a + FML.ord B a' ≤ FML.ord L (P.tau a a') := by
  rw [tau, P.ord_coord (P.conj_sub_conj _), sub_eq_add_neg]
  refine le_trans ?_ (FML.ord_add B _ _)
  rw [FML.ord_neg, P.ord_conj, min_self, FML.ord_mul, FML.ord_mul, P.ord_conj, add_comm]
  exact le_add_of_nonneg_right P.ord_traceOne_nonneg

/-- The Heisenberg element `!![1, a, b; 0, 1, -c(a); 0, 0, 1]`, `b = heisCorner a t`, of
`unitaryThree c`. -/
def heisElement (a : B) (t : L) : unitaryThree c :=
  ⟨upperThree a (P.heisCorner a t) (-c a),
    upperThree_mem_unitaryThree c P.conj_conj (P.heisCorner_add_conj a t)⟩

theorem heisElement_coe (a : B) (t : L) :
    (P.heisElement a t : GL (Fin 3) B) = upperThree a (P.heisCorner a t) (-c a) := rfl

theorem heisElement_mul (a : B) (t : L) (a' : B) (t' : L) :
    P.heisElement a t * P.heisElement a' t' =
      P.heisElement (a + a') (t + t' + P.tau a a') := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, heisElement_coe, heisElement_coe, heisElement_coe, upperThree_mul]
  congr 1
  · simp only [heisCorner, FixedFieldParameter.root_add, root_tau, map_add, map_mul, P.conj_conj]
    linear_combination (a * c a') * P.traceOne_add_conj
  · rw [map_add]
    ring

theorem heisElement_zero : P.heisElement 0 0 = 1 := by
  apply Subtype.ext
  rw [heisElement_coe, OneMemClass.coe_one]
  have h0 : P.heisCorner 0 0 = 0 := by
    simp [heisCorner, FixedFieldParameter.root]
  rw [h0, map_zero, neg_zero, upperThree_zero]

theorem coord_heisCorner_add (a : B) (t : L) :
    P.coord (P.heisCorner a t + a * c a * P.traceOne) = t := by
  rw [heisCorner, neg_mul, neg_add_cancel_comm, FixedFieldParameter.coord_root]

/-- The coroot `x ↦ diag(ι x, 1, ι x⁻¹)` of `unitaryThree c`. -/
def coroot : Lˣ →* unitaryThree c :=
  (torusThree.comp (Units.map P.embed.toMonoidHom)).codRestrict _ fun x =>
    torusThree_mem_unitaryThree c (P.conj_embed (x : L))

theorem coroot_coe (x : Lˣ) :
    (P.coroot x : GL (Fin 3) B) = torusThree (Units.map P.embed.toMonoidHom x) := rfl

theorem coroot_conj_heisElement (x : Lˣ) (a : B) (t : L) :
    P.coroot x * P.heisElement a t * (P.coroot x)⁻¹ =
      P.heisElement (P.embed x * a) ((x : L) ^ 2 * t) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, coroot_coe, heisElement_coe,
    heisElement_coe, torusThree_conj_upperThree]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  congr 1
  · simp only [heisCorner, FixedFieldParameter.root, map_mul, map_pow, P.conj_embed]
    ring
  · rw [map_mul, P.conj_embed]
    ring

theorem swap_conj_coroot (x : Lˣ) :
    (unitaryThreeSwap c)⁻¹ * P.coroot x * unitaryThreeSwap c = (P.coroot x)⁻¹ := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv, coroot_coe]
  exact swapThree_inv_conj_torusThree _

theorem residueAbsoluteNNReal_embed (t : L) :
    residueAbsoluteNNReal B (P.embed t) = residueAbsoluteNNReal L t ^ 2 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero, map_zero, zero_pow two_ne_zero]
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff L).mpr ht)
  have hB : FML.ord B (P.embed t) = (k : WithTop ℤ) := by rw [P.ord_embed, hk]
  apply NNReal.eq
  change LocalField.residueNormalizedAbsoluteValue B (P.embed t) =
    (LocalField.residueNormalizedAbsoluteValue L t) ^ 2
  rw [LocalField.residueNormalizedAbsoluteValue_of_ord_eq B hB,
    LocalField.residueNormalizedAbsoluteValue_of_ord_eq L hk.symm, P.residueCardinality_eq]
  rw [Nat.cast_pow, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_natCast _ 2, ← _root_.zpow_mul,
    mul_comm]

theorem heisElement_mem_integralMatrices_iff (a : B) (t : L) :
    (P.heisElement a t : GL (Fin 3) B) ∈ integralMatrices B 3 ↔
      (a, t) ∈ HeisenbergShell.level B L 0 := by
  rw [P.mem_level_iff, heisElement_coe]
  constructor
  · intro h
    have h1 := ((mem_integralMatrices_iff _).mp h).1 0 2
    rw [upperThree_val] at h1
    simpa using (FML.ord_nonneg_iff_mem_integer B _).mpr h1
  · intro h
    have hb : P.heisCorner a t ∈ (valuation B).integer :=
      (FML.ord_nonneg_iff_mem_integer B _).mp (by simpa using h)
    have ha : 0 ≤ FML.ord B a := by
      have h2 := h.trans ((P.ord_heisCorner a t).le.trans (min_le_left _ _))
      have h3 := (neg_half_le_iff 0 (FML.ord B a)).mpr h2
      simpa using h3
    have ha' := (FML.ord_nonneg_iff_mem_integer B a).mp ha
    have hca : -c a ∈ (valuation B).integer := by
      refine Subring.neg_mem _ ((FML.ord_nonneg_iff_mem_integer B _).mp ?_)
      rw [P.ord_conj]
      exact ha
    exact upperThree_mem_integralMatrices ha' hb hca

/-- The Iwasawa decomposition of `w⁻¹ e(a, t)` when the corner `b = heisCorner a t` has order
`-(m + 1)`: for every `y` of order `m + 1`, `w⁻¹ e(a, t) = U · h(y) · k` with `U` upper
unipotent and `k` integral.  Here `U = n(a/c(b), 1/b)` and
`k = diag(ι(y)⁻¹ c(b)⁻¹, -c(b)/b, ι(y) b) · w⁻¹ n(a/b, 1/b) w`. -/
theorem exists_swap_inv_mul_heisElement {a : B} {t : L} {m : ℕ}
    (hb : FML.ord B (P.heisCorner a t) = ((-((m + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ)) {y : Lˣ}
    (hy : FML.ord L (y : L) = (((m + 1 : ℕ) : ℤ) : WithTop ℤ)) :
    ∃ U k : unitaryThree c, (U : GL (Fin 3) B) ∈ upperUnipotent 3 B ∧
      (k : GL (Fin 3) B) ∈ integralMatrices B 3 ∧
      (unitaryThreeSwap c)⁻¹ * P.heisElement a t = U * P.coroot y * k := by
  set b := P.heisCorner a t with hbdef
  set M : ℤ := ((m + 1 : ℕ) : ℤ) with hM
  have hM1 : 1 ≤ M := by omega
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, FML.ord_zero] at hb
    exact WithTop.top_ne_coe hb
  have hcb : FML.ord B (c b) = ((-M : ℤ) : WithTop ℤ) := by rw [P.ord_conj, hb]
  have hcb0 : c b ≠ 0 := (map_ne_zero c).mpr hb0
  have hab : b + c b = -(a * c a) := P.heisCorner_add_conj a t
  have hX : FML.ord B (P.embed y) = ((M : ℤ) : WithTop ℤ) := by rw [P.ord_embed, hy]
  have ha2 : ((-M : ℤ) : WithTop ℤ) ≤ FML.ord B a + FML.ord B a := by
    rw [← hb, P.ord_heisCorner]
    exact min_le_left _ _
  have hA : 0 ≤ FML.ord B a + -((-M : ℤ) : WithTop ℤ) := by
    generalize FML.ord B a = o at ha2 ⊢
    induction o using WithTop.recTopCoe with
    | top => simp
    | coe o =>
      norm_cast at ha2 ⊢
      omega
  have key := swapThree_inv_mul_upperThree hb0 hcb0 hab
  have hU : 1 / b + c (1 / b) = -(a / c b * c (a / c b)) := by
    rw [map_div₀, map_div₀, P.conj_conj, map_one]
    field_simp
    linear_combination hab
  have hdc : -(c a / b) = -c (a / c b) := by rw [map_div₀, P.conj_conj]
  let U : unitaryThree c := ⟨upperThree (a / c b) (1 / b) (-(c a / b)), by
    rw [hdc]
    exact upperThree_mem_unitaryThree c P.conj_conj hU⟩
  refine ⟨U, (P.coroot y)⁻¹ * U⁻¹ * ((unitaryThreeSwap c)⁻¹ * P.heisElement a t),
    upperThree_mem_upperUnipotent _ _ _, ?_, by group⟩
  set X : Bˣ := Units.map P.embed.toMonoidHom y with hXdef
  have hXv : (X : B) = P.embed y := rfl
  have hk : (((P.coroot y)⁻¹ * U⁻¹ * ((unitaryThreeSwap c)⁻¹ * P.heisElement a t) :
      unitaryThree c) : GL (Fin 3) B) =
      (torusThree X)⁻¹ * (diagThree (Units.mk0 (c b) hcb0)⁻¹
        (Units.mk0 (-(c b / b)) (neg_ne_zero.mpr (div_ne_zero hcb0 hb0))) (Units.mk0 b hb0) *
        (swapThree⁻¹ * upperThree (a / b) (1 / b) (-(c a / c b)) * swapThree)) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      Subgroup.coe_inv, Subgroup.coe_inv, coroot_coe, unitaryThreeSwap_coe, heisElement_coe, key]
    change _ * (upperThree (a / c b) (1 / b) (-(c a / b)))⁻¹ * _ = _
    rw [hXdef]
    simp only [mul_assoc, inv_mul_cancel_left]
  rw [hk, ← mul_assoc, ← map_inv, torusThree_apply, diagThree_mul, inv_inv]
  have hint : ∀ x : B, 0 ≤ FML.ord B x → x ∈ (valuation B).integer := fun x hx =>
    (FML.ord_nonneg_iff_mem_integer B x).mp hx
  refine Subgroup.mul_mem _ ?_ (Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.inv_mem _ swapThree_mem_integralMatrices)
    (upperThree_mem_integralMatrices ?_ ?_ ?_)) swapThree_mem_integralMatrices)
  · have e1 : FML.ord B (((X⁻¹ * (Units.mk0 (c b) hcb0)⁻¹ : Bˣ)) : B) = 0 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Units.val_mk0,
        hXv, FML.ord_mul, AddValuation.map_inv, AddValuation.map_inv, hX, hcb]
      norm_cast
      omega
    have e2 : FML.ord B (((1 * Units.mk0 (-(c b / b))
        (neg_ne_zero.mpr (div_ne_zero hcb0 hb0)) : Bˣ)) : B) = 0 := by
      rw [one_mul, Units.val_mk0, FML.ord_neg, div_eq_mul_inv, FML.ord_mul, AddValuation.map_inv,
        hb, hcb]
      norm_cast
      omega
    have e3 : FML.ord B (((X * Units.mk0 b hb0 : Bˣ)) : B) = 0 := by
      rw [Units.val_mul, Units.val_mk0, hXv, FML.ord_mul, hX, hb]
      norm_cast
      omega
    obtain ⟨h1, h1'⟩ := mem_integer_of_ord_eq_zero e1
    obtain ⟨h2, h2'⟩ := mem_integer_of_ord_eq_zero e2
    obtain ⟨h3, h3'⟩ := mem_integer_of_ord_eq_zero e3
    exact diagThree_mem_integralMatrices h1 h1' h2 h2' h3 h3'
  · refine hint _ ?_
    rw [div_eq_mul_inv, FML.ord_mul, AddValuation.map_inv, hb]
    exact hA
  · refine hint _ ?_
    rw [one_div, AddValuation.map_inv, hb]
    norm_cast
    omega
  · refine Subring.neg_mem _ (hint _ ?_)
    rw [div_eq_mul_inv, FML.ord_mul, AddValuation.map_inv, hcb, P.ord_conj]
    exact hA

end UnramifiedFixedFieldParameter

end

end Langlands.BaseChange.Unitary
