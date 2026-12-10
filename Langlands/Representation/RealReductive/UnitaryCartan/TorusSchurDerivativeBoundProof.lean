import Langlands.Representation.RealReductive.UnitaryCartan.StableSmoothExtension
import Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurAnalysis

/-!
# Polynomial growth of the torus Schur functions and their derivatives

This file proves `TorusSchurDerivativeBoundStatement`: for every order `k` the `k`-th derivative
of the Schur function `θ ↦ s_λ(θ)` on the angle coordinates of the diagonal torus of
`∏_{i ∈ ι} U(n)` is bounded by `C (1 + ∑_{i, a} |λ_{i a}|)^d`, with `C` and `d` depending only on
`k`, `ι` and `n`.

The Schur function is a finite sum `∑_j c_j e^{i ℓ_j(θ)}` of exponentials of real linear forms
`ℓ_j`. The predicate `ExpSumBound F A R` records such a representation of `F` with
`∑_j |c_j| ≤ A` and `‖ℓ_j‖ ≤ R`; when `0 ≤ R`, it gives `‖D^k F‖ ≤ A R^k`. The predicate is
stable under sums, products and determinants, and the complete homogeneous polynomial `h_k`
evaluated at the points `e^{i θ_a}` is a sum of `binom(n + k - 1, k) ≤ (k + 1)^n` unimodular monomials with
frequencies of norm at most `k`. Expanding the Jacobi–Trudi determinant along the Leibniz formula
then bounds `A` and `R` polynomially in `1 + ∑ |λ_{i a}|`.
-/

open scoped ContDiff

noncomputable section

namespace Langlands.RealReductive

namespace TorusSchurDerivativeBound

section ExpSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `F` is a finite sum `∑_j c_j e^{i ℓ_j}` of exponentials of continuous real linear forms
`ℓ_j` on `E`, with `∑_j ‖c_j‖ ≤ A` and `‖ℓ_j‖ ≤ R` for every `j`. -/
def ExpSumBound (F : E → ℂ) (A R : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (c : κ → ℂ) (ℓ : κ → E →L[ℝ] ℝ),
    (∀ x, F x = ∑ j, c j * circlePoint (ℓ j x)) ∧ ∑ j, ‖c j‖ ≤ A ∧ ∀ j, ‖ℓ j‖ ≤ R

theorem hasDerivAt_circlePoint (t : ℝ) :
    HasDerivAt circlePoint (circlePoint t * Complex.I) t := by
  have h := ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
  simp only [id, Complex.ofReal_one, one_mul] at h
  exact h

theorem iteratedDeriv_circlePoint (k : ℕ) :
    iteratedDeriv k circlePoint = fun t => Complex.I ^ k * circlePoint t := by
  induction k with
  | zero => funext t; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [((hasDerivAt_circlePoint t).const_mul (Complex.I ^ k)).deriv]
    ring

/-- The `k`-th derivative of `x ↦ e^{i ℓ(x)}` has norm at most `‖ℓ‖^k`. -/
theorem norm_iteratedFDeriv_circlePoint_comp_le (ℓ : E →L[ℝ] ℝ) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y => circlePoint (ℓ y)) x‖ ≤ ‖ℓ‖ ^ k := by
  have h := ℓ.iteratedFDeriv_comp_right contDiff_circlePoint x (i := k)
    (by exact_mod_cast le_top)
  have h1 : ‖iteratedFDeriv ℝ k circlePoint (ℓ x)‖ = 1 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_circlePoint]
    simp [circlePoint, Complex.norm_exp_ofReal_mul_I]
  calc ‖iteratedFDeriv ℝ k (fun y => circlePoint (ℓ y)) x‖
      = ‖(iteratedFDeriv ℝ k circlePoint (ℓ x)).compContinuousLinearMap fun _ => ℓ‖ := by
        rw [← h]; rfl
    _ ≤ ‖iteratedFDeriv ℝ k circlePoint (ℓ x)‖ * ∏ _ : Fin k, ‖ℓ‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖ℓ‖ ^ k := by
        rw [h1, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

namespace ExpSumBound

theorem norm_iteratedFDeriv_le {F : E → ℂ} {A R : ℝ} (hF : ExpSumBound F A R) (hR : 0 ≤ R)
    (k : ℕ) (x : E) : ‖iteratedFDeriv ℝ k F x‖ ≤ A * R ^ k := by
  obtain ⟨κ, _, c, ℓ, hFx, hA, hℓ⟩ := hF
  have hF' : F = fun y => ∑ j, c j * circlePoint (ℓ j y) := funext hFx
  have hsmooth (j : κ) : ContDiff ℝ k (fun y => circlePoint (ℓ j y)) :=
    (contDiff_circlePoint.comp (ℓ j).contDiff).of_le (by exact_mod_cast le_top)
  have hsum : iteratedFDeriv ℝ k F x =
      ∑ j, iteratedFDeriv ℝ k (fun y => c j * circlePoint (ℓ j y)) x := by
    rw [hF']
    exact iteratedFDeriv_fun_sum_apply fun j _ =>
      (contDiff_const.mul (hsmooth j)).contDiffAt
  have hterm (j : κ) : iteratedFDeriv ℝ k (fun y => c j * circlePoint (ℓ j y)) x =
      c j • iteratedFDeriv ℝ k (fun y => circlePoint (ℓ j y)) x := by
    have := iteratedFDeriv_const_smul_apply' (a := c j) (x := x) (hsmooth j).contDiffAt
    simpa only [smul_eq_mul] using this
  rw [hsum]
  calc ‖∑ j, iteratedFDeriv ℝ k (fun y => c j * circlePoint (ℓ j y)) x‖
      ≤ ∑ j, ‖iteratedFDeriv ℝ k (fun y => c j * circlePoint (ℓ j y)) x‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖c j‖ * R ^ k := by
        gcongr with j
        rw [hterm j, norm_smul]
        exact mul_le_mul_of_nonneg_left ((norm_iteratedFDeriv_circlePoint_comp_le (ℓ j) k x).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hℓ j) k)) (norm_nonneg _)
    _ = (∑ j, ‖c j‖) * R ^ k := by rw [Finset.sum_mul]
    _ ≤ A * R ^ k := mul_le_mul_of_nonneg_right hA (pow_nonneg hR k)

theorem nonneg {F : E → ℂ} {A R : ℝ} (h : ExpSumBound F A R) : 0 ≤ A := by
  obtain ⟨κ, _, c, ℓ, -, hA, -⟩ := h
  exact (Finset.sum_nonneg fun j _ => norm_nonneg (c j)).trans hA

theorem mono {F : E → ℂ} {A R A' R' : ℝ} (h : ExpSumBound F A R) (hA : A ≤ A') (hR : R ≤ R') :
    ExpSumBound F A' R' := by
  obtain ⟨κ, _, c, ℓ, hF, hcA, hℓ⟩ := h
  exact ⟨κ, inferInstance, c, ℓ, hF, hcA.trans hA, fun j => (hℓ j).trans hR⟩

theorem congr {F G : E → ℂ} {A R : ℝ} (h : ExpSumBound F A R) (hFG : ∀ x, F x = G x) :
    ExpSumBound G A R := by
  obtain ⟨κ, _, c, ℓ, hF, hcA, hℓ⟩ := h
  exact ⟨κ, inferInstance, c, ℓ, fun x => (hFG x).symm.trans (hF x), hcA, hℓ⟩

theorem const_mul {F : E → ℂ} {A R : ℝ} (h : ExpSumBound F A R) (a : ℂ) :
    ExpSumBound (fun x => a * F x) (‖a‖ * A) R := by
  obtain ⟨κ, _, c, ℓ, hF, hcA, hℓ⟩ := h
  refine ⟨κ, inferInstance, fun j => a * c j, ℓ, fun x => ?_, ?_, hℓ⟩
  · dsimp only
    rw [hF x, Finset.mul_sum]
    simp only [mul_assoc]
  · simp only [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hcA (norm_nonneg a)

theorem mul {F G : E → ℂ} {A B R S : ℝ} (hF : ExpSumBound F A R) (hG : ExpSumBound G B S) :
    ExpSumBound (fun x => F x * G x) (A * B) (R + S) := by
  have hA0 := hF.nonneg
  obtain ⟨κ, _, c, ℓ, hFx, hcA, hℓ⟩ := hF
  obtain ⟨κ', _, c', ℓ', hGx, hcB, hℓ'⟩ := hG
  refine ⟨κ × κ', inferInstance, fun j => c j.1 * c' j.2, fun j => ℓ j.1 + ℓ' j.2,
    fun x => ?_, ?_, fun j => ?_⟩
  · dsimp only
    rw [hFx x, hGx x, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [add_apply, circlePoint_add]
    ring
  · rw [Fintype.sum_prod_type]
    simp only [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul hcA hcB (Finset.sum_nonneg fun j _ => norm_nonneg _) hA0
  · exact (norm_add_le _ _).trans (add_le_add (hℓ j.1) (hℓ' j.2))

theorem add {F G : E → ℂ} {A B R : ℝ} (hF : ExpSumBound F A R) (hG : ExpSumBound G B R) :
    ExpSumBound (fun x => F x + G x) (A + B) R := by
  obtain ⟨κ, _, c, ℓ, hFx, hcA, hℓ⟩ := hF
  obtain ⟨κ', _, c', ℓ', hGx, hcB, hℓ'⟩ := hG
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim c c', Sum.elim ℓ ℓ', fun x => ?_, ?_, ?_⟩
  · dsimp only
    rw [hFx x, hGx x, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hcA hcB
  · rintro (j | j)
    exacts [hℓ j, hℓ' j]

end ExpSumBound

theorem expSumBound_circlePoint (ℓ : E →L[ℝ] ℝ) :
    ExpSumBound (fun x => circlePoint (ℓ x)) 1 ‖ℓ‖ :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => ℓ, fun x => by simp, by simp, fun _ => le_rfl⟩

theorem expSumBound_one : ExpSumBound (fun _ : E => (1 : ℂ)) 1 0 :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun x => by simp [circlePoint_zero], by simp,
    fun _ => by simp⟩

theorem expSumBound_zero {R : ℝ} : ExpSumBound (fun _ : E => (0 : ℂ)) 0 R :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, fun x => by simp, by simp, fun j => j.elim⟩

theorem expSumBound_prod {α : Type*} (s : Finset α) {F : α → E → ℂ} {A R : α → ℝ}
    (h : ∀ i ∈ s, ExpSumBound (F i) (A i) (R i)) :
    ExpSumBound (fun x => ∏ i ∈ s, F i x) (∏ i ∈ s, A i) (∑ i ∈ s, R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (expSumBound_one (E := E))
  | @insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.prod_insert ha, Finset.sum_insert ha] using this

theorem expSumBound_sum {α : Type*} (s : Finset α) {F : α → E → ℂ} {A : α → ℝ} {R : ℝ}
    (h : ∀ i ∈ s, ExpSumBound (F i) (A i) R) :
    ExpSumBound (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, A i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (expSumBound_zero (E := E) (R := R))
  | @insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using this

theorem expSumBound_det {m : ℕ} {M : Fin m → Fin m → E → ℂ} {A R : ℝ}
    (h : ∀ a b, ExpSumBound (M a b) A R) :
    ExpSumBound (fun x => (Matrix.of fun a b => M a b x).det) (m.factorial * A ^ m) (m * R) := by
  have hterm (σ : Equiv.Perm (Fin m)) : ExpSumBound
      (fun x => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a, M (σ a) a x) (A ^ m) (m * R) := by
    have hp := expSumBound_prod (E := E) Finset.univ (F := fun a => M (σ a) a)
      (A := fun _ => A) (R := fun _ => R) (fun a _ => h (σ a) a)
    refine (hp.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)).mono ?_ ?_
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [hs, Finset.prod_const]
    · simp [Finset.sum_const]
  have hs := expSumBound_sum (E := E) Finset.univ (fun σ _ => hterm σ)
  refine (hs.congr fun x => ?_).mono ?_ le_rfl
  · rw [Matrix.det_apply']
    simp only [Matrix.of_apply]
  · simp [Finset.sum_const, Fintype.card_perm]

end ExpSum

section Torus

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem norm_proj_le (r : ι × Fin n) :
    ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × Fin n => ℝ) r)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun θ => by
    simpa using norm_le_pi_norm θ r

theorem expSumBound_monomial (i : ι) (s : Multiset (Fin n)) :
    ExpSumBound (fun θ : TorusAngles ι n => (s.map fun a => circlePoint (θ (i, a))).prod) 1
      (Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simpa using (expSumBound_one (E := TorusAngles ι n))
  | cons a s ih =>
    have := (expSumBound_circlePoint
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × Fin n => ℝ) (i, a))).mul ih
    refine (this.congr fun θ => by simp).mono (by simp) ?_
    have := norm_proj_le (ι := ι) (n := n) (i, a)
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem expSumBound_hsymm (i : ι) (k : ℕ) :
    ExpSumBound (fun θ : TorusAngles ι n => MvPolynomial.eval (fun a => circlePoint (θ (i, a)))
      (MvPolynomial.hsymm (Fin n) ℂ k)) (Fintype.card (Sym (Fin n) k)) k := by
  have := expSumBound_sum (E := TorusAngles ι n) (Finset.univ : Finset (Sym (Fin n) k))
    (F := fun s θ => ((s : Multiset (Fin n)).map fun a => circlePoint (θ (i, a))).prod)
    (A := fun _ => 1) (R := k)
    (fun s _ => by simpa using expSumBound_monomial (ι := ι) i (s : Multiset (Fin n)))
  refine (this.congr fun θ => ?_).mono (by simp) le_rfl
  simp [MvPolynomial.hsymm, map_sum, map_multiset_prod, Multiset.map_map]

theorem card_sym_le (n k : ℕ) : Fintype.card (Sym (Fin n) k) ≤ (k + 1) ^ n := by
  classical
  let f : Sym (Fin n) k → (Fin n → Fin (k + 1)) := fun s a =>
    ⟨Multiset.count a (s : Multiset (Fin n)),
      Nat.lt_succ_of_le ((Multiset.count_le_card a _).trans s.2.le)⟩
  have hf : Function.Injective f := by
    intro s t hst
    apply Sym.coe_injective
    ext a
    have := congrFun hst a
    simpa [f, Fin.ext_iff] using this
  simpa using Fintype.card_le_of_injective f hf

theorem toNat_le_of_le {z : ℤ} {K : ℝ} (hz : (z : ℝ) ≤ K) (hK : 0 ≤ K) :
    (z.toNat : ℝ) ≤ K := by
  rcases le_or_gt 0 z with h | h
  · have : ((z.toNat : ℤ) : ℝ) = (z : ℝ) := by rw [Int.toNat_of_nonneg h]
    rw [← this] at hz
    exact_mod_cast hz
  · rw [Int.toNat_eq_zero.mpr h.le]
    simpa using hK

theorem expSumBound_completeSymm (i : ι) (k : ℤ) {K : ℝ} (hk : (k.toNat : ℝ) ≤ K) :
    ExpSumBound (fun θ : TorusAngles ι n => MvPolynomial.eval (fun a => circlePoint (θ (i, a)))
      (Langlands.GeneralLinear.Spherical.completeSymm (Fin n) ℂ k)) ((K + 1) ^ n) K := by
  have hK : 0 ≤ K := (Nat.cast_nonneg _).trans hk
  unfold Langlands.GeneralLinear.Spherical.completeSymm
  split_ifs with h
  · refine (expSumBound_hsymm i k.toNat).mono ?_ hk
    calc (Fintype.card (Sym (Fin n) k.toNat) : ℝ) ≤ ((k.toNat + 1) ^ n : ℕ) := by
          exact_mod_cast card_sym_le n k.toNat
      _ ≤ (K + 1) ^ n := by
          push_cast
          gcongr
  · exact (expSumBound_zero.congr fun θ => by simp).mono (pow_nonneg (by linarith) n) le_rfl

theorem expSumBound_jacobiTrudi (i : ι) (μ : Fin n → ℤ) {K : ℝ}
    (hμ : ∀ a b : Fin n, ((μ a - a + b).toNat : ℝ) ≤ K) :
    ExpSumBound (fun θ : TorusAngles ι n => MvPolynomial.eval (fun a => circlePoint (θ (i, a)))
      (Langlands.GeneralLinear.Spherical.jacobiTrudi ℂ μ))
      (n.factorial * ((K + 1) ^ n) ^ n) (n * K) := by
  refine (expSumBound_det fun a b => expSumBound_completeSymm i (μ a - a + b) (hμ a b)).congr
    fun θ => ?_
  rw [Langlands.GeneralLinear.Spherical.jacobiTrudi, RingHom.map_det]
  rfl

theorem expSumBound_zpow (i : ι) (m : ℤ) :
    ExpSumBound (fun θ : TorusAngles ι n => (∏ a : Fin n, circlePoint (θ (i, a))) ^ m) 1
      (|(m : ℝ)| * n) := by
  let ℓ : TorusAngles ι n →L[ℝ] ℝ :=
    (m : ℝ) • ∑ a : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × Fin n => ℝ) (i, a)
  have hℓ : ‖ℓ‖ ≤ |(m : ℝ)| * n := by
    simp only [ℓ]
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => norm_proj_le (ι := ι) (n := n) (i, a)
  refine ((expSumBound_circlePoint ℓ).congr fun θ => ?_).mono le_rfl hℓ
  rw [Langlands.RealReductive.prod_circlePoint, Langlands.RealReductive.circlePoint_zpow]
  simp [ℓ]

theorem abs_torusLastWeight_le {μ : Fin n → ℤ} {T : ℝ} (hT : 1 ≤ T) (hμ : ∀ a, |(μ a : ℝ)| ≤ T) :
    |(torusLastWeight μ : ℝ)| ≤ T := by
  unfold torusLastWeight
  split_ifs
  · exact hμ _
  · simp only [Int.cast_zero, abs_zero]
    linarith

/-- The factor of the Schur function attached to `i ∈ ι`. -/
theorem expSumBound_factor (lam : ι → Fin n → ℤ) (i : ι) {T : ℝ} (hT : 1 ≤ T)
    (hlam : ∀ a, |(lam i a : ℝ)| ≤ T) :
    ExpSumBound (fun θ : TorusAngles ι n =>
      (∏ a : Fin n, circlePoint (θ (i, a))) ^ torusLastWeight (lam i) *
        MvPolynomial.eval (fun a => circlePoint (θ (i, a)))
          (Langlands.GeneralLinear.Spherical.jacobiTrudi ℂ
            fun a => lam i a - torusLastWeight (lam i)))
      (n.factorial * (((n + 3) * T) ^ n) ^ n) (2 * n * ((n + 3) * T)) := by
  have hm := abs_torusLastWeight_le hT hlam
  set m := torusLastWeight (lam i)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK : ∀ a b : Fin n,
      ((((fun a => lam i a - m) a - a + b) : ℤ).toNat : ℝ) ≤ (n + 3) * T - 1 := by
    intro a b
    refine toNat_le_of_le ?_ (by nlinarith)
    have hb : ((b : ℕ) : ℝ) ≤ n := by exact_mod_cast b.isLt.le
    have ha : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 := le_abs_self (lam i a : ℝ)
    have h2 := neg_abs_le (m : ℝ)
    have h3 := hlam a
    push_cast
    nlinarith
  have hJ := expSumBound_jacobiTrudi i (fun a => lam i a - m) hK
  have hZ := expSumBound_zpow (ι := ι) (n := n) i m
  refine (hZ.mul hJ).mono ?_ ?_
  · rw [one_mul, sub_add_cancel]
  · have hT0 : (0 : ℝ) ≤ T := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hm hn, mul_nonneg (mul_nonneg hn hn) hT0,
      mul_nonneg hn hT0]

theorem expSumBound_torusSchurValue (lam : ι → Fin n → ℤ) {T : ℝ} (hT : 1 ≤ T)
    (hlam : ∀ i a, |(lam i a : ℝ)| ≤ T) :
    ExpSumBound (torusSchurValue ι n lam)
      ((n.factorial * (((n + 3) * T) ^ n) ^ n) ^ Fintype.card ι)
      (Fintype.card ι * (2 * n * ((n + 3) * T))) := by
  have := expSumBound_prod (E := TorusAngles ι n) Finset.univ
    (fun i _ => expSumBound_factor lam i hT (hlam i))
  refine (this.congr fun θ => rfl).mono (by simp [Finset.prod_const]) (by simp [Finset.sum_const])

end Torus

theorem bound_rearrange (F Q P T : ℝ) (n c k : ℕ) :
    (F * ((Q * T) ^ n) ^ n) ^ c * (P * T) ^ k =
      F ^ c * (Q ^ (n * n)) ^ c * P ^ k * T ^ (n * n * c + k) := by
  ring

end TorusSchurDerivativeBound

open TorusSchurDerivativeBound in
/-- **Polynomial growth of the torus Schur functions and their derivatives.** For every order
`k` the `k`-th derivative of `θ ↦ s_λ(θ)` is bounded by `C (1 + ∑_{i, a} |λ_{i a}|)^d` with
`C = (n!)^{|ι|} (n + 3)^{n² |ι|} (2 n |ι| (n + 3))^k` and `d = n² |ι| + k`. -/
theorem torusSchurDerivativeBound (ι : Type*) [Fintype ι] (n : ℕ) :
    TorusSchurDerivativeBoundStatement ι n := by
  intro k
  refine ⟨(n.factorial : ℝ) ^ Fintype.card ι * ((n + 3 : ℝ) ^ (n * n)) ^ Fintype.card ι *
      (Fintype.card ι * (2 * n * (n + 3 : ℝ))) ^ k, n * n * Fintype.card ι + k, ?_⟩
  intro lam _ θ
  have hS : 0 ≤ ∑ i, ∑ a, |(lam i a : ℝ)| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => abs_nonneg _
  set T := 1 + ∑ i, ∑ a, |(lam i a : ℝ)| with hT_def
  have hT : 1 ≤ T := by linarith
  have hlam : ∀ i a, |(lam i a : ℝ)| ≤ T := fun i a => by
    have h1 : |(lam i a : ℝ)| ≤ ∑ a', |(lam i a' : ℝ)| :=
      Finset.single_le_sum (f := fun a' => |(lam i a' : ℝ)|) (fun a' _ => abs_nonneg _)
        (Finset.mem_univ a)
    have h2 : ∑ a', |(lam i a' : ℝ)| ≤ ∑ i', ∑ a', |(lam i' a' : ℝ)| :=
      Finset.single_le_sum (f := fun i' => ∑ a', |(lam i' a' : ℝ)|)
        (fun i' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hR : 0 ≤ (Fintype.card ι : ℝ) * (2 * n * ((n + 3) * T)) := by positivity
  refine ((expSumBound_torusSchurValue lam hT hlam).norm_iteratedFDeriv_le hR k θ).trans
    (le_of_eq ?_)
  have hR' : (Fintype.card ι : ℝ) * (2 * n * ((n + 3) * T)) =
      (Fintype.card ι * (2 * n * (n + 3))) * T := by ring
  rw [hR', bound_rearrange]

end Langlands.RealReductive
