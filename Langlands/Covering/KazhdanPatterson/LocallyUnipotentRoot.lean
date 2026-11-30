import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Unipotent roots of locally unipotent endomorphisms -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Polynomial (aeval)

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

section LocallyNilpotent

/-- An endomorphism `N` is locally nilpotent if every vector is killed by some power of `N`. -/
def IsLocallyNilpotent (N : Module.End k V) : Prop :=
  ∀ v : V, ∃ m : ℕ, (N ^ m) v = 0

/-- `N` is locally nilpotent exactly when its maximal generalized eigenspace for `0` is
everything. -/
theorem isLocallyNilpotent_iff_maxGenEigenspace_eq_top (N : Module.End k V) :
    IsLocallyNilpotent N ↔ N.maxGenEigenspace 0 = ⊤ := by
  rw [eq_top_iff]
  constructor
  · intro h v _
    rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
    exact h v
  · intro h v
    have hv := h (Submodule.mem_top (x := v))
    rwa [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] at hv

/-- If `P` and `Q` commute, `P ^ a` and `Q ^ b` kill `v`, then `(P + Q) ^ (a + b)` kills `v`. -/
theorem add_pow_apply_eq_zero {P Q : Module.End k V} (hc : Commute P Q) {a b : ℕ} {v : V}
    (ha : (P ^ a) v = 0) (hb : (Q ^ b) v = 0) : ((P + Q) ^ (a + b)) v = 0 := by
  rw [hc.add_pow', LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [LinearMap.smul_apply]
  rcases le_or_gt a x.1 with h | h
  · rw [(Commute.pow_pow hc x.1 x.2).eq, Module.End.mul_apply,
      Module.End.pow_map_zero_of_le h ha, map_zero, smul_zero]
  · rw [Module.End.mul_apply, Module.End.pow_map_zero_of_le (by omega) hb, map_zero, smul_zero]

/-- The sum of two commuting locally nilpotent endomorphisms is locally nilpotent. -/
theorem IsLocallyNilpotent.add {P Q : Module.End k V} (hc : Commute P Q)
    (hP : IsLocallyNilpotent P) (hQ : IsLocallyNilpotent Q) : IsLocallyNilpotent (P + Q) :=
  fun v => by
    obtain ⟨a, ha⟩ := hP v
    obtain ⟨b, hb⟩ := hQ v
    exact ⟨a + b, add_pow_apply_eq_zero hc ha hb⟩

theorem IsLocallyNilpotent.neg {P : Module.End k V} (hP : IsLocallyNilpotent P) :
    IsLocallyNilpotent (-P) :=
  fun v => by
    obtain ⟨a, ha⟩ := hP v
    exact ⟨a, by rw [neg_pow, Module.End.mul_apply, ha, map_zero]⟩

/-- If `P ^ a` kills `v` and `A` commutes with `P`, then `(P * A) ^ a` kills `v`. -/
theorem mul_pow_apply_eq_zero {P A : Module.End k V} (hc : Commute P A) {a : ℕ} {v : V}
    (ha : (P ^ a) v = 0) : ((P * A) ^ a) v = 0 := by
  rw [hc.mul_pow, (Commute.pow_pow hc a a).eq, Module.End.mul_apply, ha, map_zero]

/-- The product of a locally nilpotent endomorphism with a commuting one is locally
nilpotent. -/
theorem IsLocallyNilpotent.mul_right {P A : Module.End k V} (hc : Commute P A)
    (hP : IsLocallyNilpotent P) : IsLocallyNilpotent (P * A) :=
  fun v => by
    obtain ⟨a, ha⟩ := hP v
    exact ⟨a, mul_pow_apply_eq_zero hc ha⟩

/-- If `T - 1` is locally nilpotent, then `T` is injective. -/
theorem injective_of_isLocallyNilpotent_sub_one {T : Module.End k V}
    (hT : IsLocallyNilpotent (T - 1)) : Function.Injective T := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have h : ∀ m : ℕ, ((T - 1) ^ m) w = (-1 : k) ^ m • w := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, hw,
        Module.End.one_apply, zero_sub, pow_succ', mul_smul, neg_one_smul, smul_neg]
  obtain ⟨m, hm⟩ := hT w
  rw [h m] at hm
  exact (smul_eq_zero.mp hm).resolve_left (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))

end LocallyNilpotent

section SeriesEval

variable {N : Module.End k V}

theorem commute_aeval (N : Module.End k V) (p : Polynomial k) : Commute N (aeval N p) := by
  simpa using (Commute.all Polynomial.X p).map (aeval N)

/-- If `N ^ m` kills `v`, the value of `p(N)` at `v` depends only on the coefficients of `p`
below `m`. -/
theorem aeval_apply_eq_of_coeff_eq {p q : Polynomial k} {m : ℕ} {v : V} (hv : (N ^ m) v = 0)
    (h : ∀ i < m, p.coeff i = q.coeff i) : aeval N p v = aeval N q v := by
  obtain ⟨r, hr⟩ : (Polynomial.X ^ m : Polynomial k) ∣ p - q :=
    Polynomial.X_pow_dvd_iff.mpr fun i hi => by rw [Polynomial.coeff_sub, h i hi, sub_self]
  have h0 : aeval N (p - q) v = 0 := by
    rw [hr, mul_comm, map_mul, map_pow, Polynomial.aeval_X, Module.End.mul_apply, hv, map_zero]
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0

theorem aeval_trunc_apply_eq (f : PowerSeries k) {m m' : ℕ} {v : V} (hv : (N ^ m) v = 0)
    (hv' : (N ^ m') v = 0) :
    aeval N (PowerSeries.trunc m f) v = aeval N (PowerSeries.trunc m' f) v := by
  refine aeval_apply_eq_of_coeff_eq (m := min m m') ?_ fun i hi => ?_
  · rcases le_total m m' with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
      ite_eq_left (lt_of_lt_of_le hi (min_le_left _ _)), ite_eq_left (lt_of_lt_of_le hi (min_le_right _ _))]

/-- The value `f(N)` of a power series `f` at a locally nilpotent endomorphism `N`: on a vector
`v` killed by `N ^ m`, it is the truncation `∑_{i < m} f_i N^i` applied to `v`. -/
def seriesEval (hN : IsLocallyNilpotent N) (f : PowerSeries k) : Module.End k V where
  toFun v := aeval N (PowerSeries.trunc (Classical.choose (hN v)) f) v
  map_add' v w := by
    have hv := Classical.choose_spec (hN v)
    have hw := Classical.choose_spec (hN w)
    have hvw := Classical.choose_spec (hN (v + w))
    have hMv : (N ^ (Classical.choose (hN v) + Classical.choose (hN w))) v = 0 :=
      Module.End.pow_map_zero_of_le (Nat.le_add_right _ _) hv
    have hMw : (N ^ (Classical.choose (hN v) + Classical.choose (hN w))) w = 0 :=
      Module.End.pow_map_zero_of_le (Nat.le_add_left _ _) hw
    have hMvw : (N ^ (Classical.choose (hN v) + Classical.choose (hN w))) (v + w) = 0 := by
      rw [map_add, hMv, hMw, add_zero]
    rw [aeval_trunc_apply_eq f hvw hMvw, aeval_trunc_apply_eq f hv hMv,
      aeval_trunc_apply_eq f hw hMw, map_add]
  map_smul' c v := by
    have hv := Classical.choose_spec (hN v)
    have hcv := Classical.choose_spec (hN (c • v))
    have h' : (N ^ Classical.choose (hN v)) (c • v) = 0 := by rw [map_smul, hv, smul_zero]
    rw [RingHom.id_apply, aeval_trunc_apply_eq f hcv h', map_smul]

/-- `f(N) v = (∑_{i < m} f_i N^i) v` whenever `N ^ m` kills `v`. -/
theorem seriesEval_apply (hN : IsLocallyNilpotent N) (f : PowerSeries k) {m : ℕ} {v : V}
    (hv : (N ^ m) v = 0) : seriesEval hN f v = aeval N (PowerSeries.trunc m f) v :=
  aeval_trunc_apply_eq f (Classical.choose_spec (hN v)) hv

theorem seriesEval_mul (hN : IsLocallyNilpotent N) (f g : PowerSeries k) :
    seriesEval hN (f * g) = seriesEval hN f * seriesEval hN g := by
  ext v
  obtain ⟨m, hv⟩ := hN v
  have hw : (N ^ m) (aeval N (PowerSeries.trunc m g) v) = 0 := by
    rw [← Module.End.mul_apply, ((commute_aeval N _).pow_left m).eq, Module.End.mul_apply, hv,
      map_zero]
  rw [Module.End.mul_apply, seriesEval_apply hN g hv, seriesEval_apply hN f hw,
    seriesEval_apply hN (f * g) hv, ← Module.End.mul_apply, ← map_mul]
  refine aeval_apply_eq_of_coeff_eq hv fun i hi => ?_
  rw [PowerSeries.coeff_trunc, ite_eq_left hi, ← Polynomial.coeff_coe, Polynomial.coe_mul,
    PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hi]

theorem seriesEval_C (hN : IsLocallyNilpotent N) (c : k) :
    seriesEval hN (PowerSeries.C c) = algebraMap k (Module.End k V) c := by
  ext v
  obtain ⟨m, hv⟩ := hN v
  rw [seriesEval_apply hN _ (Module.End.pow_map_zero_of_le (Nat.le_succ m) hv),
    PowerSeries.trunc_C, Polynomial.aeval_C]

theorem seriesEval_one (hN : IsLocallyNilpotent N) : seriesEval hN 1 = 1 := by
  rw [← map_one PowerSeries.C, seriesEval_C, map_one]

theorem seriesEval_X (hN : IsLocallyNilpotent N) : seriesEval hN PowerSeries.X = N := by
  ext v
  obtain ⟨m, hv⟩ := hN v
  rw [seriesEval_apply hN _ (Module.End.pow_map_zero_of_le (Nat.le_add_right m 2) hv),
    PowerSeries.trunc_X, Polynomial.aeval_X]

theorem seriesEval_add (hN : IsLocallyNilpotent N) (f g : PowerSeries k) :
    seriesEval hN (f + g) = seriesEval hN f + seriesEval hN g := by
  ext v
  obtain ⟨m, hv⟩ := hN v
  rw [LinearMap.add_apply, seriesEval_apply hN _ hv, seriesEval_apply hN _ hv,
    seriesEval_apply hN _ hv, map_add, map_add, LinearMap.add_apply]

/-- Evaluation at a locally nilpotent endomorphism as a `k`-algebra homomorphism. -/
def seriesEvalAlgHom (hN : IsLocallyNilpotent N) : PowerSeries k →ₐ[k] Module.End k V where
  toFun := seriesEval hN
  map_one' := seriesEval_one hN
  map_mul' := seriesEval_mul hN
  map_zero' := by rw [← map_zero PowerSeries.C, seriesEval_C, map_zero]
  map_add' := seriesEval_add hN
  commutes' c := by rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    seriesEval_C]

@[simp]
theorem seriesEvalAlgHom_apply (hN : IsLocallyNilpotent N) (f : PowerSeries k) :
    seriesEvalAlgHom hN f = seriesEval hN f := rfl

/-- A linear map `φ` with `φ ∘ N = N' ∘ φ` intertwines `f(N)` and `f(N')`. -/
theorem seriesEval_naturality {W : Type*} [AddCommGroup W] [Module k W] {N' : Module.End k W}
    (hN : IsLocallyNilpotent N) (hN' : IsLocallyNilpotent N') (φ : V →ₗ[k] W)
    (hφ : N' ∘ₗ φ = φ ∘ₗ N) (f : PowerSeries k) (v : V) :
    φ (seriesEval hN f v) = seriesEval hN' f (φ v) := by
  obtain ⟨m, hv⟩ := hN v
  have hpow : ∀ i : ℕ, φ ((N ^ i) v) = (N' ^ i) (φ v) := fun i =>
    (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hφ i) v).symm
  have hv' : (N' ^ m) (φ v) = 0 := by rw [← hpow m, hv, map_zero]
  rw [seriesEval_apply hN f hv, seriesEval_apply hN' f hv', Polynomial.aeval_eq_sum_range,
    Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hpow i]

/-- An endomorphism commuting with `N` commutes with `f(N)`. -/
theorem commute_seriesEval (hN : IsLocallyNilpotent N) {A : Module.End k V} (hA : Commute A N)
    (f : PowerSeries k) : Commute A (seriesEval hN f) := by
  show A * seriesEval hN f = seriesEval hN f * A
  ext v
  exact seriesEval_naturality hN hN A hA.eq.symm f v

/-- If `N ^ m` kills `v`, then so does `(f(N) - f_0) ^ m`. -/
theorem seriesEval_sub_constantCoeff_pow_apply (hN : IsLocallyNilpotent N) (f : PowerSeries k)
    {m : ℕ} {v : V} (hv : (N ^ m) v = 0) :
    ((seriesEval hN f - algebraMap k _ (PowerSeries.constantCoeff f)) ^ m) v = 0 := by
  have hf : seriesEval hN f - algebraMap k _ (PowerSeries.constantCoeff f) =
      N * seriesEval hN (PowerSeries.mk fun p => PowerSeries.coeff (p + 1) f) := by
    have e : seriesEval hN f = seriesEval hN ((PowerSeries.X * PowerSeries.mk fun p =>
        PowerSeries.coeff (p + 1) f) + PowerSeries.C (PowerSeries.constantCoeff f)) :=
      congrArg _ (PowerSeries.eq_X_mul_shift_add_const f)
    rw [e]
    simp only [← seriesEvalAlgHom_apply, map_add, map_mul]
    simp only [seriesEvalAlgHom_apply, seriesEval_X, seriesEval_C, add_sub_cancel_right]
  rw [hf]
  exact mul_pow_apply_eq_zero ((commute_seriesEval hN (Commute.refl N) _)) hv

end SeriesEval

section Root

variable [CharZero k]

/-- An endomorphism `T` is locally unipotent if `T - 1` is locally nilpotent. -/
abbrev IsLocallyUnipotent (T : Module.End k V) : Prop :=
  IsLocallyNilpotent (T - 1)

/-- The binomial series of `(1 + X) ^ (1 / d)`. -/
def rootSeries (d : ℕ) : PowerSeries k :=
  PowerSeries.binomialSeries k ((d : ℚ)⁻¹)

theorem binomialSeries_pow (r : ℚ) (n : ℕ) :
    PowerSeries.binomialSeries k r ^ n = PowerSeries.binomialSeries k ((n : ℚ) * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]
    congr 1
    push_cast
    ring

theorem rootSeries_pow {d : ℕ} (hd : d ≠ 0) : rootSeries (k := k) d ^ d = 1 + PowerSeries.X := by
  rw [rootSeries, binomialSeries_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd)]
  simpa using PowerSeries.binomialSeries_nat (A := k) (R := ℚ) 1

theorem constantCoeff_rootSeries (d : ℕ) : PowerSeries.constantCoeff (rootSeries (k := k) d) = 1 :=
  PowerSeries.binomialSeries_constantCoeff _

/-- The unipotent `d`-th root `T ^ (1 / d)` of a locally unipotent `T`: the binomial series of
`(1 + X) ^ (1 / d)` evaluated at `T - 1`. -/
def unipotentRoot (d : ℕ) {T : Module.End k V} (hT : IsLocallyUnipotent T) : Module.End k V :=
  seriesEval hT (rootSeries d)

variable {T : Module.End k V}

/-- `(T ^ (1 / d)) ^ d = T`. -/
theorem unipotentRoot_pow {d : ℕ} (hd : d ≠ 0) (hT : IsLocallyUnipotent T) :
    unipotentRoot d hT ^ d = T := by
  have h : seriesEvalAlgHom (N := T - 1) hT (rootSeries d) ^ d = T := by
    rw [← map_pow, rootSeries_pow hd, map_add, map_one, seriesEvalAlgHom_apply, seriesEval_X,
      add_sub_cancel]
  exact h

/-- If `(T - 1) ^ m` kills `v`, then so does `(T ^ (1 / d) - 1) ^ m`. -/
theorem unipotentRoot_sub_one_pow_apply (d : ℕ) (hT : IsLocallyUnipotent T) {m : ℕ} {v : V}
    (hv : ((T - 1) ^ m) v = 0) : ((unipotentRoot d hT - 1) ^ m) v = 0 := by
  have h := seriesEval_sub_constantCoeff_pow_apply hT (rootSeries d) hv
  rwa [constantCoeff_rootSeries, map_one] at h

theorem isLocallyUnipotent_unipotentRoot (d : ℕ) (hT : IsLocallyUnipotent T) :
    IsLocallyUnipotent (unipotentRoot d hT) :=
  fun v => by
    obtain ⟨m, hm⟩ := hT v
    exact ⟨m, unipotentRoot_sub_one_pow_apply d hT hm⟩

/-- An endomorphism commuting with `T` commutes with `T ^ (1 / d)`. -/
theorem commute_unipotentRoot (d : ℕ) (hT : IsLocallyUnipotent T) {A : Module.End k V}
    (hA : Commute A T) : Commute A (unipotentRoot d hT) :=
  commute_seriesEval hT (hA.sub_right (Commute.one_right A)) _

/-- A linear map `φ` with `φ ∘ T = T' ∘ φ` intertwines `T ^ (1 / d)` and `T' ^ (1 / d)`. -/
theorem unipotentRoot_naturality {W : Type*} [AddCommGroup W] [Module k W]
    {T' : Module.End k W} (d : ℕ) (hT : IsLocallyUnipotent T) (hT' : IsLocallyUnipotent T')
    (φ : V →ₗ[k] W) (hφ : T' ∘ₗ φ = φ ∘ₗ T) (v : V) :
    φ (unipotentRoot d hT v) = unipotentRoot d hT' (φ v) :=
  seriesEval_naturality hT hT' φ (by rw [LinearMap.sub_comp, LinearMap.comp_sub, hφ]; rfl) _ v

omit [CharZero k] in
theorem add_pow_succ_apply {R D : Module.End k V} (hc : Commute R D) {u : V} (hu : D (D u) = 0)
    (n : ℕ) : ((R + D) ^ (n + 1)) u = (R ^ (n + 1)) u + (n + 1) • (R ^ n) (D u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : D ((R ^ (n + 1)) u) = (R ^ (n + 1)) (D u) := by
      rw [← Module.End.mul_apply, (hc.symm.pow_right (n + 1)).eq, Module.End.mul_apply]
    have h2 : D ((R ^ n) (D u)) = 0 := by
      rw [← Module.End.mul_apply, (hc.symm.pow_right n).eq, Module.End.mul_apply, hu, map_zero]
    have h3 : R ((R ^ n) (D u)) = (R ^ (n + 1)) (D u) := by
      rw [pow_succ' R n, Module.End.mul_apply]
    have h4 : R ((R ^ (n + 1)) u) = (R ^ (n + 1 + 1)) u := by
      rw [pow_succ' R (n + 1), Module.End.mul_apply]
    rw [pow_succ', Module.End.mul_apply, ih, LinearMap.add_apply, map_add, map_add, map_nsmul,
      map_nsmul, h1, h2, h3, h4, smul_zero, add_zero, add_assoc, ← succ_nsmul]

/-- Uniqueness of unipotent roots: a locally unipotent `S` with `S ^ d = T` is `T ^ (1 / d)`. -/
theorem eq_unipotentRoot {d : ℕ} (hd : d ≠ 0) (hT : IsLocallyUnipotent T) {S : Module.End k V}
    (hS : IsLocallyUnipotent S) (hST : S ^ d = T) : S = unipotentRoot d hT := by
  have hSTc : Commute S T := hST ▸ Commute.self_pow S d
  have hSR : Commute S (unipotentRoot d hT) := commute_unipotentRoot d hT hSTc
  have hR := isLocallyUnipotent_unipotentRoot d hT
  have hD : IsLocallyNilpotent (S - unipotentRoot d hT) := by
    have e : S - unipotentRoot d hT = (S - 1) + -(unipotentRoot d hT - 1) := by abel
    rw [e]
    exact IsLocallyNilpotent.add (((hSR.sub_left (Commute.one_left _)).sub_right
      (Commute.one_right _)).neg_right) hS hR.neg
  have hRinj : Function.Injective (unipotentRoot d hT) :=
    injective_of_isLocallyNilpotent_sub_one hR
  have hRD : Commute (unipotentRoot d hT) (S - unipotentRoot d hT) :=
    (hSR.symm).sub_right (Commute.refl _)
  have key : ∀ u : V, (S - unipotentRoot d hT) ((S - unipotentRoot d hT) u) = 0 →
      (S - unipotentRoot d hT) u = 0 := by
    intro u hu
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd
    have hexp := add_pow_succ_apply hRD hu n
    rw [add_sub_cancel, hST, unipotentRoot_pow hd hT, left_eq_add,
      ← Nat.cast_smul_eq_nsmul (M := V) k, smul_eq_zero] at hexp
    have hn : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h0 := hexp.resolve_left hn
    have hinj : Function.Injective (unipotentRoot (n + 1) hT ^ n) := by
      rw [Module.End.coe_pow]
      exact hRinj.iterate n
    exact hinj (by rw [h0, map_zero])
  have hall : ∀ m : ℕ, ∀ v : V, ((S - unipotentRoot d hT) ^ m) v = 0 →
      (S - unipotentRoot d hT) v = 0 := by
    intro m
    induction m with
    | zero =>
      intro v hv
      rw [pow_zero, Module.End.one_apply] at hv
      rw [hv, map_zero]
    | succ m ih =>
      intro v hv
      cases m with
      | zero => rwa [zero_add, pow_one] at hv
      | succ m =>
        apply ih v
        rw [pow_succ', Module.End.mul_apply]
        apply key
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply] at hv
        exact hv
  ext v
  obtain ⟨m, hm⟩ := hD v
  have h := hall m v hm
  rwa [LinearMap.sub_apply, sub_eq_zero] at h

omit [CharZero k] in
/-- The product of commuting locally unipotent endomorphisms is locally unipotent. -/
theorem IsLocallyUnipotent.mul {T₁ T₂ : Module.End k V} (hc : Commute T₁ T₂)
    (h₁ : IsLocallyUnipotent T₁) (h₂ : IsLocallyUnipotent T₂) : IsLocallyUnipotent (T₁ * T₂) := by
  have e : T₁ * T₂ - 1 = (T₁ - 1) * T₂ + (T₂ - 1) := by noncomm_ring
  unfold IsLocallyUnipotent
  rw [e]
  have hc' : Commute (T₁ - 1) T₂ := hc.sub_left (Commute.one_left _)
  exact IsLocallyNilpotent.add ((hc'.sub_right (Commute.one_right _)).mul_left
    ((Commute.refl T₂).sub_right (Commute.one_right _))) (h₁.mul_right hc') h₂

omit [CharZero k] in
/-- Powers of a locally unipotent endomorphism are locally unipotent. -/
theorem IsLocallyUnipotent.pow {S : Module.End k V} (hS : IsLocallyUnipotent S) (n : ℕ) :
    IsLocallyUnipotent (S ^ n) := by
  induction n with
  | zero => exact fun v => ⟨1, by rw [pow_zero, sub_self, pow_one, LinearMap.zero_apply]⟩
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul (Commute.self_pow S n).symm hS

/-- For commuting locally unipotent `T₁`, `T₂`, `(T₁ T₂) ^ (1 / d) = T₁ ^ (1 / d) T₂ ^ (1 / d)`. -/
theorem unipotentRoot_mul {d : ℕ} (hd : d ≠ 0) {T₁ T₂ : Module.End k V} (hc : Commute T₁ T₂)
    (h₁ : IsLocallyUnipotent T₁) (h₂ : IsLocallyUnipotent T₂) (h₁₂ : IsLocallyUnipotent (T₁ * T₂)) :
    unipotentRoot d h₁₂ = unipotentRoot d h₁ * unipotentRoot d h₂ := by
  have hc₂ : Commute (unipotentRoot d h₂) T₁ := (commute_unipotentRoot d h₂ hc).symm
  have hc₁₂ : Commute (unipotentRoot d h₂) (unipotentRoot d h₁) := commute_unipotentRoot d h₁ hc₂
  symm
  refine eq_unipotentRoot hd h₁₂ ((isLocallyUnipotent_unipotentRoot d h₁).mul hc₁₂.symm
    (isLocallyUnipotent_unipotentRoot d h₂)) ?_
  rw [hc₁₂.symm.mul_pow, unipotentRoot_pow hd, unipotentRoot_pow hd]

/-- `(S ^ d) ^ (1 / d) = S` for locally unipotent `S`. -/
theorem unipotentRoot_pow_self {d : ℕ} (hd : d ≠ 0) {S : Module.End k V} (hS : IsLocallyUnipotent S)
    (hSd : IsLocallyUnipotent (S ^ d)) : unipotentRoot d hSd = S :=
  (eq_unipotentRoot hd hSd hS rfl).symm

end Root

end Langlands.KazhdanPatterson
