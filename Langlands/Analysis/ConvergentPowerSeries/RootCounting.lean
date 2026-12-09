import Langlands.Analysis.ConvergentPowerSeries.Composition
import Langlands.Analysis.SeveralComplex.FiniteProjectionZariskiClosed

/-!
# Local root counting for a family of polynomials

Variables `Fin (r + 1)`: the variable `0` is the polynomial variable `u`, the variables `Fin.succ`
are the parameters `w`. A point is written `Fin.cons t c` with `t ∈ ℂ` and `c ∈ ℂ^r`.

Let `m` be a polynomial in `u` with coefficients polynomials in `w`, such that `m(0, u)` has a zero
of order exactly `e` at `u = 0`, and such that `m(c, ·)` has only simple roots when `d(c) ≠ 0` for a
nonzero polynomial `d`. The main result `eq_zero_of_forall_root` says: a convergent power series
`S` of degree `< e` in `u` that vanishes near the origin at all points `(c, t)` with `m(c, t) = 0`
and `d(c) ≠ 0` is zero.

The proof follows the classical argument. Weierstrass division of `u^e` by `m` gives
`u^e = Q m + R` with `Q` a unit and `R` of degree `< e` in `u` vanishing at `w = 0`, so that
`W = u^e - R = Q m` is a Weierstrass polynomial. For small `c` all roots of `W(c, ·)` are small,
they are roots of `m(c, ·)`, and when `d(c) ≠ 0` they are simple (the derivative of `W(c, ·) =
Q(c, ·) m(c, ·)` at a double root would make the root double for `m(c, ·)`). Hence `W(c, ·)` has
`e` distinct roots, at which `S(c, ·)` vanishes, so the coefficients of `S(c, ·)` vanish. The
points with `d(c) ≠ 0` are dense, and the coefficients of `S` are zero by continuity.
-/

open scoped ENNReal NNReal Topology
open MvPowerSeries Filter

namespace Langlands.Analysis.ConvergentPowerSeries

/-! ### Finite sums and evaluation -/

section Sums

variable {σ : Type*} [Fintype σ]

theorem isConvergent_sum {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ ℂ}
    (hF : ∀ i ∈ s, IsConvergent (F i)) : IsConvergent (∑ i ∈ s, F i) :=
  mem_convergentSubalgebra.mp
    (Subalgebra.sum_mem _ fun i hi => mem_convergentSubalgebra.mpr (hF i hi))

theorem isConvergent_X_pow (i : σ) (k : ℕ) : IsConvergent (X i ^ k : MvPowerSeries σ ℂ) :=
  mem_convergentSubalgebra.mp (Subalgebra.pow_mem _ (X_mem_convergentSubalgebra i) k)

theorem eval_sum_eventuallyEq {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ ℂ}
    (hF : ∀ i, IsConvergent (F i)) :
    eval (∑ i ∈ s, F i) =ᶠ[𝓝 0] fun z => ∑ i ∈ s, eval (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun z => by simp [eval_zero]
  | insert a s ha ih =>
    filter_upwards [(hF a).eval_add_eventuallyEq (isConvergent_sum s fun i _ => hF i), ih]
      with z h1 h2
    rw [Finset.sum_insert ha, h1, Pi.add_apply, h2, Finset.sum_insert ha]

theorem eval_X_pow [DecidableEq σ] (i : σ) (k : ℕ) (z : σ → ℂ) :
    eval (X i ^ k : MvPowerSeries σ ℂ) z = z i ^ k := by
  have : (X i ^ k : MvPowerSeries σ ℂ) =
      ((MvPolynomial.X i ^ k : MvPolynomial σ ℂ) : MvPowerSeries σ ℂ) := by
    simp [MvPolynomial.coe_pow, MvPolynomial.coe_X]
  rw [this, eval_coe]
  simp

theorem eval_zero_eq_constantCoeff (F : MvPowerSeries σ ℂ) :
    eval F 0 = constantCoeff F := by
  classical
  unfold eval
  rw [tsum_eq_single 0 fun d hd => ?_]
  · simp [monomialValue]
  · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Finsupp.ext h)
    simp only [monomialValue, Pi.zero_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]

theorem IsConvergent.eventually_analyticAt {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    ∀ᶠ z in 𝓝 0, AnalyticAt ℂ (eval F) z :=
  hF.analyticAt.eventually_analyticAt

theorem IsConvergent.tendsto_eval {F : MvPowerSeries σ ℂ} (hF : IsConvergent F) :
    Tendsto (eval F) (𝓝 0) (𝓝 (constantCoeff F)) := by
  have := hF.analyticAt.continuousAt.tendsto
  rwa [eval_zero_eq_constantCoeff] at this

end Sums

/-! ### Series of bounded degree in the variable `0` -/

section Zero

variable {r : ℕ}

theorem zero_notMem_range_succEmb :
    (0 : Fin (r + 1)) ∉ Set.range (Fin.succEmb r) := by
  rintro ⟨j, hj⟩
  exact Fin.succ_ne_zero j hj

theorem exists_embDomain_succEmb_eq (γ : Fin (r + 1) →₀ ℕ) (h : γ 0 = 0) :
    ∃ γ' : Fin r →₀ ℕ, Finsupp.embDomain (Fin.succEmb r) γ' = γ := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun j => γ (Fin.succ j), ?_⟩
  ext k
  induction k using Fin.cases with
  | zero => rw [Finsupp.embDomain_of_notMem_range _ _ _ zero_notMem_range_succEmb, h]
  | succ j =>
    have := Finsupp.embDomain_apply_self (Fin.succEmb r)
      (Finsupp.equivFunOnFinite.symm fun j => γ (Fin.succ j)) j
    simpa using this

theorem coeff_rename_succEmb_of_ne_zero (p : MvPowerSeries (Fin r) ℂ)
    {γ : Fin (r + 1) →₀ ℕ} (h : γ 0 ≠ 0) :
    coeff γ (rename (Fin.succEmb r) p) = 0 := by
  refine coeff_rename_eq_zero _ _ fun ⟨y, hy⟩ => h ?_
  rw [← hy, ← Finsupp.embDomain_eq_mapDomain]
  exact Finsupp.embDomain_of_notMem_range _ _ _ zero_notMem_range_succEmb

/-- The coefficient series of `u ^ k` in a series in the variables `Fin (r + 1)`, `u = X 0`. -/
noncomputable def uCoeff (k : ℕ) (R : MvPowerSeries (Fin (r + 1)) ℂ) : MvPowerSeries (Fin r) ℂ :=
  killCompl (Fin.succEmb r) (shiftCoeff 0 k R)

theorem isConvergent_uCoeff (k : ℕ) {R : MvPowerSeries (Fin (r + 1)) ℂ} (hR : IsConvergent R) :
    IsConvergent (uCoeff k R) :=
  isConvergent_killCompl _ (isConvergent_shiftCoeff 0 k hR)

theorem constantCoeff_uCoeff (k : ℕ) (R : MvPowerSeries (Fin (r + 1)) ℂ) :
    constantCoeff (uCoeff k R) = coeff (Finsupp.single 0 k) R := by
  rw [← coeff_zero_eq_constantCoeff_apply, uCoeff, coeff_killCompl, coeff_shiftCoeff]
  simp

/-- A series of degree `< a` in the variable `0` is a polynomial in this variable whose
coefficients are series in the remaining variables. -/
theorem eq_sum_X_zero_pow_mul_rename {a : ℕ} {R : MvPowerSeries (Fin (r + 1)) ℂ}
    (hR : ∀ β, coeff β R ≠ 0 → β 0 < a) :
    R = ∑ i ∈ Finset.range a, X 0 ^ i * rename (Fin.succEmb r) (uCoeff i R) := by
  classical
  ext β
  rw [map_sum]
  have hterm : ∀ i, coeff β (X 0 ^ i * rename (Fin.succEmb r) (uCoeff i R)) =
      if i = β 0 then coeff β R else 0 := by
    intro i
    rw [coeff_X_pow_mul']
    by_cases hi : i ≤ β 0
    · rw [ite_eq_left hi]
      by_cases hi' : i = β 0
      · rw [ite_eq_left hi']
        obtain ⟨γ', hγ'⟩ := exists_embDomain_succEmb_eq (β - Finsupp.single 0 i)
          (by simp [hi'])
        rw [← hγ', coeff_embDomain_rename, uCoeff, coeff_killCompl, coeff_shiftCoeff, hγ',
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
      · rw [ite_eq_right hi']
        refine coeff_rename_succEmb_of_ne_zero _ ?_
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
    · rw [ite_eq_right hi, ite_eq_right fun h : i = β 0 => hi h.le]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (Finset.range a) (β 0) fun _ => coeff β R]
  by_cases hβ : β 0 < a
  · rw [ite_eq_left (Finset.mem_range.mpr hβ)]
  · rw [ite_eq_right fun h => hβ (Finset.mem_range.mp h)]
    by_contra h
    exact hβ (hR β h)

/-- The evaluation of a polynomial in `u` with convergent coefficients. -/
theorem eval_sum_X_zero_pow_mul_rename (a : ℕ) {ρ : ℕ → MvPowerSeries (Fin r) ℂ}
    (hρ : ∀ k, IsConvergent (ρ k)) :
    eval (∑ i ∈ Finset.range a, X 0 ^ i * rename (Fin.succEmb r) (ρ i)) =ᶠ[𝓝 0]
      fun z => ∑ i ∈ Finset.range a, z 0 ^ i * eval (ρ i) (Fin.tail z) := by
  have hc : ∀ i, IsConvergent (X 0 ^ i * rename (Fin.succEmb r) (ρ i) :
      MvPowerSeries (Fin (r + 1)) ℂ) :=
    fun i => (isConvergent_X_pow 0 i).mul (isConvergent_rename _ (hρ i))
  have hall : ∀ᶠ z in 𝓝 (0 : Fin (r + 1) → ℂ), ∀ i ∈ Finset.range a,
      eval (X 0 ^ i * rename (Fin.succEmb r) (ρ i)) z = z 0 ^ i * eval (ρ i) (Fin.tail z) := by
    rw [Finset.eventually_all]
    intro i _
    filter_upwards [(isConvergent_X_pow 0 i).eval_mul_eventuallyEq
      (isConvergent_rename (Fin.succEmb r) (hρ i))] with z hz
    rw [hz, Pi.mul_apply, eval_X_pow, eval_rename]
    rfl
  filter_upwards [eval_sum_eventuallyEq (Finset.range a) hc, hall] with z h1 h2
  rw [h1]
  exact Finset.sum_congr rfl h2

end Zero

/-! ### Weierstrass preparation in the variable `0` -/

section Preparation

variable {r : ℕ}

/-- The embedding of the `u`-axis. -/
def uAxis (r : ℕ) : Unit ↪ Fin (r + 1) := ⟨fun _ => 0, fun _ _ _ => rfl⟩

/-- **Weierstrass preparation** from division: dividing `u ^ e` by a series `g` regular of order
`e` in `u = X 0` gives `u ^ e = Q g + R` with `Q` a unit and `R` of degree `< e` in `u` whose
restriction to the `u`-axis vanishes. -/
theorem exists_preparation {e : ℕ} {g : MvPowerSeries (Fin (r + 1)) ℂ} (hg : IsConvergent g)
    (hreg : ∀ k < e, coeff (Finsupp.single 0 k) g = 0) (he : coeff (Finsupp.single 0 e) g ≠ 0) :
    ∃ Q R : MvPowerSeries (Fin (r + 1)) ℂ, IsConvergent Q ∧ IsConvergent R ∧
      X 0 ^ e = Q * g + R ∧ constantCoeff Q ≠ 0 ∧ (∀ β, coeff β R ≠ 0 → β 0 < e) ∧
      ∀ k, coeff (Finsupp.single 0 k) R = 0 := by
  classical
  have hregW : ∀ (_ : Fin 1) (β : Fin (r + 1) →₀ ℕ),
      partialDegree (Finset.univ.erase 0) β = 0 → β 0 < e → coeff β g = 0 := by
    intro _ β hβ hβe
    have hβ' : β = Finsupp.single 0 (β 0) := by
      ext i
      induction i using Fin.cases with
      | zero => simp
      | succ i =>
        unfold partialDegree at hβ
        have := (Finset.sum_eq_zero_iff.mp hβ) i.succ (by simp [Fin.succ_ne_zero])
        rw [this, Finsupp.single_apply, ite_eq_right (Fin.succ_ne_zero i).symm]
    rw [hβ']
    exact hreg _ hβe
  obtain ⟨Q, R, hQ, hR, hdiv, hred⟩ := exists_eq_sum_mul_add_of_regular
    (k := 1) (t := fun _ => (0 : Fin (r + 1))) (Function.injective_of_subsingleton _)
    (a := fun _ => e) (W := Finset.univ.erase 0) (fun _ => Finset.notMem_erase _ _)
    (g := fun _ => g) (fun _ => hg) hregW (fun _ => he) (isConvergent_X_pow 0 e)
  rw [Fin.sum_univ_one] at hdiv
  have hred' : ∀ β, coeff β R ≠ 0 → β 0 < e := fun β hβ => hred β hβ 0
  set κ := killCompl (R := ℂ) (uAxis r) with hκdef
  have hκ : ∀ (F : MvPowerSeries (Fin (r + 1)) ℂ) (k : ℕ),
      coeff (Finsupp.single () k) (κ F) = coeff (Finsupp.single 0 k) F := by
    intro F k
    rw [hκdef, coeff_killCompl, Finsupp.embDomain_single]
    rfl
  have hsingle : ∀ m : Unit →₀ ℕ, m = Finsupp.single () (m ()) := fun m =>
    Finsupp.ext fun u => by cases u; simp
  have hdvd : (X () : MvPowerSeries Unit ℂ) ^ e ∣ κ g := by
    rw [MvPowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [hsingle m, hκ]
    exact hreg _ hm
  obtain ⟨h, hh⟩ := hdvd
  have hκX : κ (X 0 ^ e) = X () ^ e := by
    rw [map_pow]
    congr 1
    exact killCompl_X (R := ℂ) (e := uAxis r) ()
  have himg := congrArg κ hdiv
  rw [hκX, map_add, map_mul, hh] at himg
  have hRdvd : (X () : MvPowerSeries Unit ℂ) ^ e ∣ κ R :=
    ⟨1 - κ (Q 0) * h, by linear_combination -himg⟩
  have hR0 : κ R = 0 := by
    refine MvPowerSeries.ext fun m => ?_
    rw [map_zero]
    by_cases hm : m () < e
    · exact MvPowerSeries.X_pow_dvd_iff.mp hRdvd m hm
    · rw [hsingle m, hκ]
      by_contra hne
      have := hred' _ hne
      simp only [Finsupp.single_eq_same] at this
      exact hm this
  rw [hR0, add_zero] at himg
  have hcoeff := congrArg (coeff (Finsupp.single () e)) himg
  rw [show κ (Q 0) * (X () ^ e * h) = X () ^ e * (κ (Q 0) * h) by ring, coeff_X_pow_mul',
    ite_eq_left (by simp), coeff_X_pow, ite_eq_left rfl, tsub_self,
    coeff_zero_eq_constantCoeff_apply, map_mul] at hcoeff
  have hQ0 : constantCoeff (κ (Q 0)) ≠ 0 := left_ne_zero_of_mul (hcoeff ▸ one_ne_zero)
  refine ⟨Q 0, R, hQ 0, hR, hdiv, ?_, hred', fun k => ?_⟩
  · rwa [← coeff_zero_eq_constantCoeff_apply, hκdef, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply] at hQ0
  · rw [← hκ, hR0, map_zero]

end Preparation

/-! ### The polynomial `m` as a series -/

section Poly

variable {r : ℕ}

/-- A polynomial in `u` with polynomial coefficients in `w`, as a polynomial in `Fin (r + 1)`
variables (`u = X 0`). -/
noncomputable def mvOfPoly (m : Polynomial (MvPolynomial (Fin r) ℂ)) :
    MvPolynomial (Fin (r + 1)) ℂ :=
  (MvPolynomial.finSuccEquiv ℂ r).symm m

theorem eval_mvOfPoly (m : Polynomial (MvPolynomial (Fin r) ℂ)) (z : Fin (r + 1) → ℂ) :
    MvPolynomial.eval z (mvOfPoly m) = (m.map (MvPolynomial.eval (Fin.tail z))).eval (z 0) := by
  conv_lhs => rw [← Fin.cons_self_tail z]
  rw [mvOfPoly, MvPolynomial.eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply]

theorem coeff_single_mvOfPoly (m : Polynomial (MvPolynomial (Fin r) ℂ)) (k : ℕ) :
    coeff (Finsupp.single 0 k) ((mvOfPoly m : MvPolynomial (Fin (r + 1)) ℂ) :
      MvPowerSeries (Fin (r + 1)) ℂ) = (m.map (MvPolynomial.eval 0)).coeff k := by
  have hcons : (Finsupp.cons k 0 : Fin (r + 1) →₀ ℕ) = Finsupp.single 0 k := by
    ext i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp
  rw [MvPolynomial.coeff_coe, ← hcons, ← MvPolynomial.finSuccEquiv_coeff_coeff, mvOfPoly,
    AlgEquiv.apply_symm_apply, Polynomial.coeff_map, MvPolynomial.eval_zero,
    MvPolynomial.constantCoeff_eq]

end Poly

/-! ### Roots of one-variable polynomials -/

section OneVariable

/-- Roots of `t ^ e = ∑_{i<e} a_i t ^ i` with small coefficients are small. -/
theorem norm_lt_of_pow_eq_sum {e : ℕ} (he : 0 < e) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {a : ℕ → ℂ} (ha : ∀ i < e, ‖a i‖ < ε ^ e / e) {t : ℂ}
    (ht : t ^ e = ∑ i ∈ Finset.range e, a i * t ^ i) : ‖t‖ < ε := by
  by_contra h
  push Not at h
  have ht0 : 0 < ‖t‖ := hε.trans_le h
  have hbound : ∀ i ∈ Finset.range e, ε ^ e * ‖t‖ ^ i ≤ ‖t‖ ^ e := by
    intro i hi
    have hi' : i ≤ e := (Finset.mem_range.mp hi).le
    calc ε ^ e * ‖t‖ ^ i ≤ ε ^ (e - i) * ‖t‖ ^ i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε.le hε1 (Nat.sub_le e i))
            (by positivity)
      _ ≤ ‖t‖ ^ (e - i) * ‖t‖ ^ i := by gcongr
      _ = ‖t‖ ^ e := by rw [← pow_add, Nat.sub_add_cancel hi']
  have hlt : ‖t‖ ^ e < ‖t‖ ^ e := by
    calc ‖t‖ ^ e = ‖∑ i ∈ Finset.range e, a i * t ^ i‖ := by rw [← ht, norm_pow]
      _ ≤ ∑ i ∈ Finset.range e, ‖a i‖ * ‖t‖ ^ i := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp [norm_pow]
      _ < ∑ i ∈ Finset.range e, ε ^ e / e * ‖t‖ ^ i := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr he.ne')
            fun i hi => ?_
          exact mul_lt_mul_of_pos_right (ha i (Finset.mem_range.mp hi)) (pow_pos ht0 i)
      _ ≤ ∑ i ∈ Finset.range e, ‖t‖ ^ e / e := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (hbound i hi) (Nat.cast_nonneg e)
      _ = ‖t‖ ^ e := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
          field_simp
  exact lt_irrefl _ hlt

/-- If `w = q p` near a root `t` of `p`, with `q` differentiable at `t`, then
`w' (t) = q (t) p' (t)`. -/
theorem derivative_eval_eq_of_eventuallyEq {w p : Polynomial ℂ} {q : ℂ → ℂ} {t : ℂ}
    (hq : DifferentiableAt ℂ q t) (h : (fun s => w.eval s) =ᶠ[𝓝 t] fun s => q s * p.eval s)
    (hp : p.eval t = 0) : w.derivative.eval t = q t * p.derivative.eval t := by
  have h1 := Polynomial.hasDerivAt w t
  have h2 := (hq.hasDerivAt.mul (Polynomial.hasDerivAt p t)).congr_of_eventuallyEq h
  rw [h1.unique h2, hp, mul_zero, zero_add]

/-- A nonzero complex polynomial with only simple roots has `natDegree` distinct roots. -/
theorem card_roots_toFinset_of_simple {w : Polynomial ℂ} (hw : w ≠ 0)
    (hsimple : ∀ t, w.eval t = 0 → w.derivative.eval t ≠ 0) :
    w.roots.toFinset.card = w.natDegree := by
  classical
  have hnodup : w.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [Polynomial.count_roots]
    by_contra h
    push Not at h
    obtain ⟨h0, h1⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hw).mp h
    exact hsimple t h0 h1
  rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree]

/-- The monic polynomial `X ^ e - ∑_{i<e} a_i X ^ i`. -/
noncomputable def monicOfCoeffs (e : ℕ) (a : ℕ → ℂ) : Polynomial ℂ :=
  Polynomial.X ^ e - ∑ i ∈ Finset.range e, Polynomial.C (a i) * Polynomial.X ^ i

/-- The polynomial `∑_{i<e} b_i X ^ i`. -/
noncomputable def polyOfCoeffs (e : ℕ) (b : ℕ → ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range e, Polynomial.C (b i) * Polynomial.X ^ i

theorem natDegree_polyOfCoeffs_lt {e : ℕ} (he : 0 < e) (b : ℕ → ℂ) :
    (polyOfCoeffs e b).natDegree < e := by
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
    (Nat.sub_lt he one_pos)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))

theorem coeff_polyOfCoeffs {e : ℕ} (b : ℕ → ℂ) {i : ℕ} (hi : i < e) :
    (polyOfCoeffs e b).coeff i = b i := by
  classical
  rw [polyOfCoeffs, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range e) i, ite_eq_left (Finset.mem_range.mpr hi)]

theorem eval_polyOfCoeffs (e : ℕ) (b : ℕ → ℂ) (t : ℂ) :
    (polyOfCoeffs e b).eval t = ∑ i ∈ Finset.range e, t ^ i * b i := by
  rw [polyOfCoeffs, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem natDegree_monicOfCoeffs {e : ℕ} (he : 0 < e) (a : ℕ → ℂ) :
    (monicOfCoeffs e a).natDegree = e := by
  have h := natDegree_polyOfCoeffs_lt he a
  unfold polyOfCoeffs at h
  unfold monicOfCoeffs
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
  rwa [Polynomial.natDegree_X_pow]

theorem eval_monicOfCoeffs (e : ℕ) (a : ℕ → ℂ) (t : ℂ) :
    (monicOfCoeffs e a).eval t = t ^ e - ∑ i ∈ Finset.range e, t ^ i * a i := by
  rw [monicOfCoeffs, Polynomial.eval_sub, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_congr rfl fun i _ => mul_comm (a i) (t ^ i)]

end OneVariable

/-! ### The root counting theorem -/

section Main

variable {r : ℕ}

theorem differentiableAt_cons (c : Fin r → ℂ) (t : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ => (Fin.cons s c : Fin (r + 1) → ℂ)) t := by
  rw [differentiableAt_pi]
  intro i
  induction i using Fin.cases with
  | zero => simp
  | succ j => simp

theorem norm_cons_lt {δ : ℝ} {t : ℂ} {c : Fin r → ℂ} (ht : ‖t‖ < δ) (hc : ‖c‖ < δ) :
    ‖(Fin.cons t c : Fin (r + 1) → ℂ)‖ < δ := by
  have hδ : 0 < δ := (norm_nonneg t).trans_lt ht
  rw [pi_norm_lt_iff hδ]
  intro i
  induction i using Fin.cases with
  | zero => simpa using ht
  | succ j => simpa using (norm_le_pi_norm c j).trans_lt hc

/-- **Local root counting.** Let `m` be a polynomial in `u = X 0` with polynomial coefficients
in the remaining variables `w`, such that `m(0, u)` vanishes to order exactly `e` at `u = 0`,
and such that `m(c, ·)` has only simple roots whenever `d(c) ≠ 0`, for a nonzero polynomial `d`.
A convergent power series `S` of degree `< e` in `u` that vanishes near the origin at every
point `(t, c)` with `m(c, t) = 0` and `d(c) ≠ 0` is zero. -/
theorem eq_zero_of_forall_root {e : ℕ} (m : Polynomial (MvPolynomial (Fin r) ℂ))
    (hreg : ∀ k < e, (m.map (MvPolynomial.eval 0)).coeff k = 0)
    (he : (m.map (MvPolynomial.eval 0)).coeff e ≠ 0)
    {d : MvPolynomial (Fin r) ℂ} (hd : d ≠ 0)
    (hsimple : ∀ c, MvPolynomial.eval c d ≠ 0 → ∀ t, (m.map (MvPolynomial.eval c)).eval t = 0 →
      (m.map (MvPolynomial.eval c)).derivative.eval t ≠ 0)
    {S : MvPowerSeries (Fin (r + 1)) ℂ} (hS : IsConvergent S)
    (hSred : ∀ β, coeff β S ≠ 0 → β 0 < e)
    (hSzero : ∀ᶠ z in 𝓝 0, (m.map (MvPolynomial.eval (Fin.tail z))).eval (z 0) = 0 →
      MvPolynomial.eval (Fin.tail z) d ≠ 0 → eval S z = 0) :
    S = 0 := by
  classical
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · ext β
    by_contra h
    exact Nat.not_lt_zero _ (hSred β h)
  obtain ⟨Q, R, hQ, hR, hdiv, hQ0, hRred, hR0⟩ := exists_preparation
    (isConvergent_coe (mvOfPoly m))
    (fun k hk => by rw [coeff_single_mvOfPoly]; exact hreg k hk)
    (by rw [coeff_single_mvOfPoly]; exact he)
  have hρ : ∀ k, IsConvergent (uCoeff k R) := fun k => isConvergent_uCoeff k hR
  have hs : ∀ k, IsConvergent (uCoeff k S) := fun k => isConvergent_uCoeff k hS
  have hρ0 : ∀ k, constantCoeff (uCoeff k R) = 0 := fun k => by
    rw [constantCoeff_uCoeff]; exact hR0 k
  have hRsum : eval R =ᶠ[𝓝 0]
      fun z => ∑ i ∈ Finset.range e, z 0 ^ i * eval (uCoeff i R) (Fin.tail z) := by
    have h := eval_sum_X_zero_pow_mul_rename e hρ
    rwa [← eq_sum_X_zero_pow_mul_rename hRred] at h
  have hSsum : eval S =ᶠ[𝓝 0]
      fun z => ∑ i ∈ Finset.range e, z 0 ^ i * eval (uCoeff i S) (Fin.tail z) := by
    have h := eval_sum_X_zero_pow_mul_rename e hs
    rwa [← eq_sum_X_zero_pow_mul_rename hSred] at h
  -- `u ^ e - R = Q m` near the origin
  have hW : ∀ᶠ z in 𝓝 (0 : Fin (r + 1) → ℂ),
      z 0 ^ e - ∑ i ∈ Finset.range e, z 0 ^ i * eval (uCoeff i R) (Fin.tail z) =
        eval Q z * (m.map (MvPolynomial.eval (Fin.tail z))).eval (z 0) := by
    have hdiv' : Q * ((mvOfPoly m : MvPolynomial (Fin (r + 1)) ℂ) :
        MvPowerSeries (Fin (r + 1)) ℂ) = X 0 ^ e - R := by
      rw [hdiv]; ring
    filter_upwards [hRsum, hQ.eval_mul_eventuallyEq (isConvergent_coe (mvOfPoly m)),
      (isConvergent_X_pow 0 e).eval_sub_eventuallyEq hR] with z h1 h2 h3
    rw [Pi.sub_apply] at h3
    rw [← h1, ← eval_X_pow 0 e z, ← h3, ← hdiv', h2, Pi.mul_apply, eval_coe, eval_mvOfPoly]
  have hQne : ∀ᶠ z in 𝓝 (0 : Fin (r + 1) → ℂ), eval Q z ≠ 0 :=
    hQ.tendsto_eval.eventually_ne hQ0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hW.and (hSsum.and (hQne.and (hQ.eventually_analyticAt.and hSzero))))
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min δ 1 := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ lt_min hδ one_pos
  have hεδ : ε ≤ δ := hεdef ▸ min_le_left _ _
  have hε1 : ε ≤ 1 := hεdef ▸ min_le_right _ _
  have hεe : (0 : ℝ) < ε ^ e / e := div_pos (pow_pos hε e) (Nat.cast_pos.mpr he0)
  -- the parameter neighbourhood
  have hpar : ∀ᶠ c in 𝓝 (0 : Fin r → ℂ), ‖c‖ < ε ∧
      (∀ i ∈ Finset.range e, ‖eval (uCoeff i R) c‖ < ε ^ e / e) ∧
      ∀ i ∈ Finset.range e, AnalyticAt ℂ (eval (uCoeff i S)) c := by
    have h1 : ∀ᶠ c in 𝓝 (0 : Fin r → ℂ),
        ∀ i ∈ Finset.range e, ‖eval (uCoeff i R) c‖ < ε ^ e / e := by
      rw [Finset.eventually_all]
      intro i _
      have := (hρ i).tendsto_eval
      rw [hρ0] at this
      filter_upwards [this (Metric.ball_mem_nhds 0 hεe)] with c hc
      simpa using hc
    have h2 : ∀ᶠ c in 𝓝 (0 : Fin r → ℂ),
        ∀ i ∈ Finset.range e, AnalyticAt ℂ (eval (uCoeff i S)) c := by
      rw [Finset.eventually_all]
      exact fun i _ => (hs i).eventually_analyticAt
    filter_upwards [Metric.ball_mem_nhds (0 : Fin r → ℂ) hε, h1, h2] with c hc h1c h2c
    exact ⟨mem_ball_zero_iff.mp hc, h1c, h2c⟩
  obtain ⟨δ', hδ', hpar'⟩ := Metric.eventually_nhds_iff_ball.mp hpar
  -- on each good fibre, the coefficients of `S` vanish
  have hfib : ∀ c ∈ Metric.ball (0 : Fin r → ℂ) δ', MvPolynomial.eval c d ≠ 0 →
      ∀ i ∈ Finset.range e, eval (uCoeff i S) c = 0 := by
    intro c hc hdc
    obtain ⟨hcε, hcρ, -⟩ := hpar' c hc
    obtain ⟨w, hwdef⟩ : ∃ w, w = monicOfCoeffs e (fun i => eval (uCoeff i R) c) := ⟨_, rfl⟩
    have hwdeg : w.natDegree = e := hwdef ▸ natDegree_monicOfCoeffs he0 _
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, Polynomial.natDegree_zero] at hwdeg
      exact he0.ne hwdeg
    have hsmall : ∀ t, w.eval t = 0 → ‖t‖ < ε := by
      intro t ht
      rw [hwdef, eval_monicOfCoeffs, sub_eq_zero] at ht
      refine norm_lt_of_pow_eq_sum he0 hε hε1 (a := fun i => eval (uCoeff i R) c)
        (fun i hi => hcρ i (Finset.mem_range.mpr hi)) ?_
      rw [ht]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hpt : ∀ t, ‖t‖ < ε → (Fin.cons t c : Fin (r + 1) → ℂ) ∈ Metric.ball 0 δ := by
      intro t ht
      rw [mem_ball_zero_iff]
      exact norm_cons_lt (ht.trans_le hεδ) (hcε.trans_le hεδ)
    have hwQ : ∀ t, (Fin.cons t c : Fin (r + 1) → ℂ) ∈ Metric.ball 0 δ →
        w.eval t = eval Q (Fin.cons t c) * (m.map (MvPolynomial.eval c)).eval t := by
      intro t ht
      have h := (hball _ ht).1
      simp only [Fin.cons_zero, Fin.tail_cons] at h
      rw [hwdef, eval_monicOfCoeffs]
      exact h
    have hroot : ∀ t, w.eval t = 0 → (Fin.cons t c : Fin (r + 1) → ℂ) ∈ Metric.ball 0 δ ∧
        (m.map (MvPolynomial.eval c)).eval t = 0 := by
      intro t ht
      have hb := hpt t (hsmall t ht)
      refine ⟨hb, ?_⟩
      have h := hwQ t hb
      rw [ht] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (hball _ hb).2.2.1
    have hsimp : ∀ t, w.eval t = 0 → w.derivative.eval t ≠ 0 := by
      intro t ht
      obtain ⟨hb, hmt⟩ := hroot t ht
      have hnear : ∀ᶠ s in 𝓝 t, (Fin.cons s c : Fin (r + 1) → ℂ) ∈ Metric.ball 0 δ :=
        (differentiableAt_cons c t).continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds hb)
      have hQa : DifferentiableAt ℂ (eval Q) (Fin.cons t c : Fin (r + 1) → ℂ) :=
        (hball _ hb).2.2.2.1.differentiableAt
      have hQd : DifferentiableAt ℂ (fun s => eval Q (Fin.cons s c : Fin (r + 1) → ℂ)) t :=
        DifferentiableAt.comp (g := eval Q) t hQa (differentiableAt_cons c t)
      rw [derivative_eval_eq_of_eventuallyEq hQd (hnear.mono fun s hs => hwQ s hs) hmt]
      exact mul_ne_zero (hball _ hb).2.2.1 (hsimple c hdc t hmt)
    have hcard : w.roots.toFinset.card = e := by
      rw [card_roots_toFinset_of_simple hw0 hsimp, hwdeg]
    have hSc : polyOfCoeffs e (fun i => eval (uCoeff i S) c) = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ w.roots.toFinset
        (fun t ht => ?_) (by rw [hcard]; exact natDegree_polyOfCoeffs_lt he0 _)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hw0, Polynomial.IsRoot.def] at ht
      obtain ⟨hb, hmt⟩ := hroot t ht
      have h := (hball _ hb).2.1
      have hz := (hball _ hb).2.2.2.2
      simp only [Fin.cons_zero, Fin.tail_cons] at h hz
      rw [eval_polyOfCoeffs, ← h]
      exact hz hmt hdc
    intro i hi
    rw [← coeff_polyOfCoeffs (fun i => eval (uCoeff i S) c) (Finset.mem_range.mp hi), hSc,
      Polynomial.coeff_zero]
  -- density of `d ≠ 0` and continuity
  have hD := Langlands.Analysis.SeveralComplex.dense_setOf_eval_ne_zero hd
  have hzero : ∀ i ∈ Finset.range e, uCoeff i S = 0 := by
    intro i hi
    refine (hs i).eq_zero_of_eval_eventuallyEq_zero ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Fin r → ℂ) hδ'] with c hc
    have hcl := hD.open_subset_closure_inter Metric.isOpen_ball hc
    have hcont : ContinuousWithinAt (eval (uCoeff i S))
        (Metric.ball 0 δ' ∩ {c | MvPolynomial.eval c d ≠ 0}) c :=
      ((hpar' c hc).2.2 i hi).continuousAt.continuousWithinAt
    have hsub : eval (uCoeff i S) '' (Metric.ball 0 δ' ∩ {c | MvPolynomial.eval c d ≠ 0}) ⊆
        {0} := by
      rintro _ ⟨c', ⟨hc', hdc'⟩, rfl⟩
      exact hfib c' hc' hdc' i hi
    have hmem := closure_mono hsub (hcont.mem_closure_image hcl)
    rw [closure_singleton] at hmem
    exact hmem
  rw [eq_sum_X_zero_pow_mul_rename hSred]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hzero i hi, map_zero, mul_zero]

end Main

end Langlands.Analysis.ConvergentPowerSeries
