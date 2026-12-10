import Langlands.Representation.RealReductive.UnitaryEulerPoincare.TwistedCentralizerMass

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.UnitaryEulerPoincare

open Matrix MeasureTheory Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

variable {n : ℕ}

/-! ## Twisted conjugacy as an equivalence relation -/

section TwistedConjugacy

variable {G : Type*} [Group G] {F : Type*} [FunLike F G G] [MonoidHomClass F G G] {θ : F}

theorem isTwistedConjugate_top_symm {δ δ' : G} (h : IsTwistedConjugate ⊤ θ δ δ') :
    IsTwistedConjugate ⊤ θ δ' δ := by
  obtain ⟨x, -, hx⟩ := h
  refine ⟨x⁻¹, Subgroup.mem_top _, ?_⟩
  rw [← hx, map_inv]
  group

theorem isTwistedConjugate_top_trans {δ δ' δ'' : G} (h : IsTwistedConjugate ⊤ θ δ δ')
    (h' : IsTwistedConjugate ⊤ θ δ' δ'') : IsTwistedConjugate ⊤ θ δ δ'' := by
  obtain ⟨x, -, hx⟩ := h
  obtain ⟨y, -, hy⟩ := h'
  refine ⟨x * y, Subgroup.mem_top _, ?_⟩
  rw [← hy, ← hx, map_mul]
  group

end TwistedConjugacy

/-! ## Diagonal points -/

section Diagonal

/-- The diagonal point of `GL_n(ℂ)` with nonzero entries `a`. -/
def diagUnit (a : Fin n → ℂ) (ha : ∀ k, a k ≠ 0) : ComplexGroup n where
  val := fun _ => diagonal a
  inv := fun _ => diagonal a⁻¹
  val_inv := by
    funext u
    change diagonal a * diagonal a⁻¹ = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    exact mul_inv_cancel₀ (ha k)
  inv_val := by
    funext u
    change diagonal a⁻¹ * diagonal a = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    exact inv_mul_cancel₀ (ha k)

theorem diagUnit_mul (a b : Fin n → ℂ) (ha : ∀ k, a k ≠ 0) (hb : ∀ k, b k ≠ 0) :
    diagUnit a ha * diagUnit b hb =
      diagUnit (fun k => a k * b k) (fun k => mul_ne_zero (ha k) (hb k)) := by
  apply Units.ext
  funext u
  change diagonal a * diagonal b = diagonal _
  rw [diagonal_mul_diagonal]

theorem diagUnit_inv (a : Fin n → ℂ) (ha : ∀ k, a k ≠ 0) :
    (diagUnit a ha)⁻¹ = diagUnit (fun k => (a k)⁻¹) (fun k => inv_ne_zero (ha k)) :=
  Units.ext rfl

theorem diagUnit_eq_iff {a b : Fin n → ℂ} {ha : ∀ k, a k ≠ 0} {hb : ∀ k, b k ≠ 0} :
    diagUnit a ha = diagUnit b hb ↔ a = b := by
  constructor
  · intro h
    have h' : diagonal a = diagonal b :=
      congrArg (fun g : ComplexGroup n => (g : MatrixAlgebra n) ()) h
    exact diagonal_injective h'
  · rintro rfl
    rfl

theorem unitDiagonal_eq_diagUnit (d : Fin n → ℂ) (hd : ∀ k, ‖d k‖ = 1) :
    unitDiagonal d hd = diagUnit d (fun k h => by
      have h1 := hd k
      rw [h, norm_zero] at h1
      exact zero_ne_one h1) :=
  Units.ext rfl

theorem commute_diagonal (a b : Fin n → ℂ) :
    Commute (fun _ => diagonal a : MatrixAlgebra n) (fun _ => diagonal b) := by
  show (fun _ => diagonal a : MatrixAlgebra n) * (fun _ => diagonal b) =
    (fun _ => diagonal b) * (fun _ => diagonal a)
  funext u
  change diagonal a * diagonal b = diagonal b * diagonal a
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext k
  exact mul_comm _ _

/-- A unit commuting with a regular unit that commutes with every diagonal matrix is diagonal. -/
theorem exists_eq_diagUnit_of_commute {D δ : ComplexGroup n} (hD : ClozelRealPlace.IsRegular D)
    (hDd : ∀ b : Fin n → ℂ, Commute (fun _ => diagonal b : MatrixAlgebra n) D.val)
    (h : Commute δ D) : ∃ (a : Fin n → ℂ) (ha : ∀ k, a k ≠ 0), δ = diagUnit a ha := by
  let c : Fin n → ℂ := fun k => ((k : ℕ) : ℂ)
  have hc := commute_of_commute_regular hD (commute_val h) (hDd c)
  have hoff : ∀ i j, i ≠ j → δ.val () i j = 0 := by
    intro i j hij
    have h1 := congrFun (congrFun (congrFun hc.eq ()) i) j
    simp only [Pi.mul_apply, mul_diagonal, diagonal_mul] at h1
    have hcij : c i ≠ c j := fun h => hij (Fin.ext (Nat.cast_injective h))
    have h2 : δ.val () i j * (c j - c i) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd (sub_eq_zero.mp h3).symm hcij
  let a : Fin n → ℂ := fun k => δ.val () k k
  have hval : δ.val = fun _ => diagonal a := by
    funext u
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [a]
    · rw [diagonal_apply_ne _ hij]
      exact hoff i j hij
  have ha : ∀ k, a k ≠ 0 := by
    intro k hk
    have h1 := congrFun δ.val_inv ()
    rw [hval] at h1
    have h2 := congrFun (congrFun h1 k) k
    simp only [Pi.mul_apply, diagonal_mul, Pi.one_apply, one_apply_eq] at h2
    rw [hk, zero_mul] at h2
    exact zero_ne_one h2
  exact ⟨a, ha, Units.ext hval⟩

variable {p : ℕ} {σ : AlgebraInvolution ℝ (MatrixAlgebra n)}
  (hσ : ∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)
include hσ

theorem apply_diagonal (a : Fin n → ℂ) :
    σ (fun _ => diagonal a) = fun _ => diagonal (star a) := by
  funext u
  rw [show u = () from rfl, hσ, star_eq_conjTranspose, diagonal_conjTranspose, signatureMatrix,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext k
  split_ifs <;> simp

theorem inverseUnits_diagUnit (a : Fin n → ℂ) (ha : ∀ k, a k ≠ 0) :
    σ.inverseUnits (diagUnit a ha) =
      diagUnit (fun k => (star (a k))⁻¹) (fun k => inv_ne_zero (star_ne_zero.mpr (ha k))) := by
  apply Units.ext
  change σ (fun _ => diagonal a⁻¹) = fun _ => diagonal _
  rw [apply_diagonal hσ]
  funext u
  congr 1
  funext k
  simp

theorem twistedNorm_diagUnit (a : Fin n → ℂ) (ha : ∀ k, a k ≠ 0) :
    σ.twistedNorm (diagUnit a ha) = diagUnit (fun k => a k * (star (a k))⁻¹)
      (fun k => mul_ne_zero (ha k) (inv_ne_zero (star_ne_zero.mpr (ha k)))) := by
  rw [AlgebraInvolution.twistedNorm, inverseUnits_diagUnit hσ, diagUnit_mul]

theorem twistedConj_diagUnit (x a : Fin n → ℂ) (hx : ∀ k, x k ≠ 0) (ha : ∀ k, a k ≠ 0) :
    twistedConj σ.inverseUnits (diagUnit x hx) (diagUnit a ha) =
      diagUnit (fun k => (x k)⁻¹ * a k * (star (x k))⁻¹)
        (fun k => mul_ne_zero (mul_ne_zero (inv_ne_zero (hx k)) (ha k))
          (inv_ne_zero (star_ne_zero.mpr (hx k)))) := by
  rw [twistedConj_apply, inverseUnits_diagUnit hσ, diagUnit_inv, diagUnit_mul, diagUnit_mul]

end Diagonal

/-! ## Signs -/

section Signs

/-- The sign `±1` of a Boolean. -/
def signOf (b : Bool) : ℂ := if b then 1 else -1

theorem signOf_mul_self (b : Bool) : signOf b * signOf b = 1 := by
  cases b <;> simp [signOf]

theorem norm_signOf (b : Bool) : ‖signOf b‖ = 1 := by
  cases b <;> simp [signOf]

theorem mul_star_of_norm_eq_one {e : ℂ} (he : ‖e‖ = 1) : e * star e = 1 := by
  change e * (starRingEnd ℂ) e = 1
  rw [Complex.mul_conj', he]
  simp

theorem star_inv_of_norm_eq_one {e : ℂ} (he : ‖e‖ = 1) : (star e)⁻¹ = e :=
  inv_eq_of_mul_eq_one_left (mul_star_of_norm_eq_one he)

/-- Positive real twisted rescaling cannot change a sign. -/
theorem eq_of_signOf {b b' : Bool} {x e : ℂ} (hx : x ≠ 0) (he : e ≠ 0)
    (h : x⁻¹ * (signOf b * e) * (star x)⁻¹ = signOf b' * e) : b = b' := by
  have hsx : star x ≠ 0 := star_ne_zero.mpr hx
  have h1 : signOf b * e = signOf b' * e * (x * star x) := by
    rw [← h]
    field_simp
  have h3 : x * star x = (Complex.normSq x : ℂ) := Complex.mul_conj x
  rw [h3] at h1
  have h2 : signOf b = signOf b' * (Complex.normSq x : ℂ) := by
    apply mul_right_cancel₀ he
    rw [h1]
    ring
  have hN := Complex.normSq_pos.mpr hx
  have h4 := congrArg Complex.re h2
  cases b <;> cases b' <;> simp [signOf] at h4 ⊢ <;> linarith

/-- A nonzero `a` with `a / ā = e²`, `|e| = 1`, is a positive multiple of `± e`. -/
theorem exists_sign_scale {a e : ℂ} (ha : a ≠ 0) (he : ‖e‖ = 1)
    (h : a * (star a)⁻¹ = e * e) :
    ∃ (s : Bool) (r : ℝ), 0 < r ∧ a = (r : ℂ) * (signOf s * e) := by
  have hee := mul_star_of_norm_eq_one he
  have he0 : e ≠ 0 := fun h0 => by simp [h0] at he
  have hsa : star a ≠ 0 := star_ne_zero.mpr ha
  have ha' : a = e * e * star a := by
    rw [← h]
    field_simp
  set b := a * star e with hb
  have hbreal : star b = b := by
    rw [hb, star_mul', star_star]
    linear_combination (-(star e)) * ha' + (-(star a * e)) * hee
  have hb' : (b.re : ℂ) = b := Complex.conj_eq_iff_re.mp hbreal
  have hb0 : b ≠ 0 := mul_ne_zero ha (star_ne_zero.mpr he0)
  have hre0 : b.re ≠ 0 := fun h0 => hb0 (by rw [← hb', h0, Complex.ofReal_zero])
  have hab : a = (b.re : ℂ) * e := by
    rw [hb', hb]
    linear_combination (-a) * hee
  refine ⟨decide (0 < b.re), |b.re|, abs_pos.mpr hre0, ?_⟩
  rw [hab]
  by_cases h0 : 0 < b.re
  · simp [h0, signOf, abs_of_pos h0]
  · have hneg : b.re < 0 := lt_of_le_of_ne (not_lt.mp h0) hre0
    simp [h0, signOf, abs_of_neg hneg]

end Signs

/-! ## The count -/

section Count

variable {p : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
  (hσ : ∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)

/-- The representatives `diag(± e_k)` of the twisted classes with norm `diag(e_k²)`. -/
def signedDiagonal (e : Fin n → ℂ) (he : ∀ k, ‖e k‖ = 1) (s : Fin n → Bool) : ComplexGroup n :=
  diagUnit (fun k => signOf (s k) * e k) fun k h => by
    have := congrArg norm h
    rw [norm_mul, norm_signOf, he k, norm_zero] at this
    norm_num at this

include hσ

theorem twistedNorm_signedDiagonal (e : Fin n → ℂ) (he : ∀ k, ‖e k‖ = 1) (s : Fin n → Bool) :
    σ.twistedNorm (signedDiagonal e he s) =
      diagUnit (fun k => e k * e k) (fun k h => by
        have := congrArg norm h
        rw [norm_mul, he k, norm_zero] at this
        norm_num at this) := by
  rw [signedDiagonal, twistedNorm_diagUnit hσ, diagUnit_eq_iff]
  funext k
  have h1 : ‖signOf (s k) * e k‖ = 1 := by rw [norm_mul, norm_signOf, he k, one_mul]
  rw [star_inv_of_norm_eq_one h1]
  linear_combination (e k * e k) * signOf_mul_self (s k)

/-- Twisted classes of signed diagonals with a common regular norm are distinct. -/
theorem eq_of_isTwistedConjugate_signedDiagonal (e : Fin n → ℂ) (he : ∀ k, ‖e k‖ = 1)
    (hreg : ClozelRealPlace.IsRegular (σ.twistedNorm (signedDiagonal e he (fun _ => true))))
    {s s' : Fin n → Bool}
    (h : IsTwistedConjugate ⊤ σ.inverseUnits (signedDiagonal e he s) (signedDiagonal e he s')) :
    s = s' := by
  obtain ⟨x, -, hx⟩ := h
  have hDs : ∀ s, σ.twistedNorm (signedDiagonal e he s) =
      σ.twistedNorm (signedDiagonal e he (fun _ => true)) := fun s => by
    rw [twistedNorm_signedDiagonal σ hσ, twistedNorm_signedDiagonal σ hσ]
  set D := σ.twistedNorm (signedDiagonal e he (fun _ => true))
  have hN := AlgebraInvolution.twistedNorm_twistedConj σ x (signedDiagonal e he s)
  rw [twistedConj_apply, hx, hDs, hDs] at hN
  have hxD : Commute x D := by
    show x * D = D * x
    calc x * D = x * (x⁻¹ * D * x) := by rw [← hN]
      _ = D * x := by group
  have hDd : ∀ b : Fin n → ℂ, Commute (fun _ => diagonal b : MatrixAlgebra n) D.val := by
    intro b
    rw [show D = _ from twistedNorm_signedDiagonal σ hσ e he (fun _ => true)]
    exact commute_diagonal b _
  obtain ⟨y, hy, rfl⟩ := exists_eq_diagUnit_of_commute hreg hDd hxD
  have hx' := hx
  rw [← twistedConj_apply, signedDiagonal, signedDiagonal, twistedConj_diagUnit hσ,
    diagUnit_eq_iff] at hx'
  funext k
  have he0 : e k ≠ 0 := fun h0 => by simpa [h0] using he k
  exact eq_of_signOf (hy k) he0 (congrFun hx' k)

/-- Every point whose norm is conjugate to `diag(e_k²)` is twisted conjugate to a signed
diagonal. -/
theorem exists_isTwistedConjugate_signedDiagonal (e : Fin n → ℂ) (he : ∀ k, ‖e k‖ = 1)
    (hreg : ClozelRealPlace.IsRegular (σ.twistedNorm (signedDiagonal e he (fun _ => true))))
    (δ' : ComplexGroup n)
    (h : IsConj (σ.twistedNorm δ') (σ.twistedNorm (signedDiagonal e he (fun _ => true)))) :
    ∃ s, IsTwistedConjugate ⊤ σ.inverseUnits (signedDiagonal e he s) δ' := by
  set D := σ.twistedNorm (signedDiagonal e he (fun _ => true)) with hDdef
  have hD : D = diagUnit (fun k => e k * e k) _ := twistedNorm_signedDiagonal σ hσ e he _
  have hDU : D ∈ σ.unitary := by
    have hd1 : ∀ k, ‖e k * e k‖ = 1 := fun k => by rw [norm_mul, he k, one_mul]
    rw [hD, show diagUnit (fun k => e k * e k) _ = unitDiagonal (fun k => e k * e k) hd1 from
      (unitDiagonal_eq_diagUnit _ hd1).symm]
    exact unitDiagonal_mem_unitary σ hσ _ hd1
  obtain ⟨y, hy⟩ := isConj_iff.mp h
  set δ'' := twistedConj σ.inverseUnits y⁻¹ δ' with hδ''
  have hN : σ.twistedNorm δ'' = (⟨D, hDU⟩ : σ.unitary) := by
    rw [hδ'', AlgebraInvolution.twistedNorm_twistedConj, inv_inv, hy]
  have h1 : IsTwistedConjugate ⊤ σ.inverseUnits δ'' δ' := by
    refine ⟨y, Subgroup.mem_top _, ?_⟩
    rw [hδ'', twistedConj_apply, map_inv, inv_inv]
    group
  have hDd : ∀ b : Fin n → ℂ, Commute (fun _ => diagonal b : MatrixAlgebra n) D.val := by
    intro b
    rw [hD]
    exact commute_diagonal b _
  obtain ⟨a, ha, hδa⟩ := exists_eq_diagUnit_of_commute hreg hDd (commute_of_twistedNorm hN)
  have hN' : σ.twistedNorm (diagUnit a ha) = D := by rw [← hδa]; exact hN
  rw [twistedNorm_diagUnit hσ, hD, diagUnit_eq_iff] at hN'
  choose s r hr hrs using fun k => exists_sign_scale (ha k) (he k) (congrFun hN' k)
  have hsqrt : ∀ k, ((Real.sqrt (r k))⁻¹ : ℂ) ≠ 0 := fun k => by
    have := Real.sqrt_pos.mpr (hr k)
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr this.ne')
  refine ⟨s, isTwistedConjugate_top_trans ?_ (hδa ▸ h1)⟩
  refine ⟨diagUnit (fun k => ((Real.sqrt (r k) : ℝ) : ℂ)⁻¹) hsqrt, Subgroup.mem_top _, ?_⟩
  rw [← twistedConj_apply, signedDiagonal, twistedConj_diagUnit hσ, diagUnit_eq_iff]
  funext k
  rw [hrs k, inv_inv]
  have hstar : star ((Real.sqrt (r k) : ℝ) : ℂ)⁻¹ = ((Real.sqrt (r k) : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hstar, inv_inv]
  have hsq : ((Real.sqrt (r k) : ℝ) : ℂ) * ((Real.sqrt (r k) : ℝ) : ℂ) = (r k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hr k).le]
  linear_combination (signOf (s k) * e k) * hsq

/-- **Count of the stable twisted class**: a stable twisted class with regular elliptic norm
consists of `2^n` twisted conjugacy classes. -/
theorem twisted_class_count (μG : Measure (ComplexGroup n)) (δ : ComplexGroup n)
    (hr : ClozelRealPlace.IsRegular (σ.twistedNorm δ))
    (hel : ClozelRealPlace.IsElliptic (σ.twistedNorm δ)) (c : ℝ)
    (M : TwistedStableClass σ μG δ c) : M.size = 2 ^ n := by
  obtain ⟨d, hd, hD⟩ := exists_isConj_unitDiagonal hr hel
  let e : Fin n → ℂ := fun k => Complex.exp ((Complex.arg (d k) / 2 : ℝ) * Complex.I)
  have he1 : ∀ k, ‖e k‖ = 1 := fun k => Complex.norm_exp_ofReal_mul_I _
  have hee : ∀ k, e k * e k = d k := by
    intro k
    simp only [e, ← Complex.exp_add]
    have h := Complex.norm_mul_exp_arg_mul_I (d k)
    rw [hd k, Complex.ofReal_one, one_mul] at h
    refine Eq.trans ?_ h
    congr 1
    push_cast
    ring
  have hND : σ.twistedNorm (signedDiagonal e he1 (fun _ => true)) = unitDiagonal d hd := by
    rw [twistedNorm_signedDiagonal σ hσ, unitDiagonal_eq_diagUnit, diagUnit_eq_iff]
    exact funext hee
  have hND' : ∀ s, σ.twistedNorm (signedDiagonal e he1 s) =
      σ.twistedNorm (signedDiagonal e he1 (fun _ => true)) := fun s => by
    rw [twistedNorm_signedDiagonal σ hσ, twistedNorm_signedDiagonal σ hσ]
  rw [← hND] at hD
  have hreg := (isRegular_iff_and_isElliptic_iff_of_isConj hD).1.1 hr
  have hex : ∀ i, ∃ s, IsTwistedConjugate ⊤ σ.inverseUnits (signedDiagonal e he1 s)
      (M.representatives i) := fun i =>
    exists_isTwistedConjugate_signedDiagonal σ hσ e he1 hreg _
      ((M.stablyConjugate i).symm.trans hD)
  choose S hS using hex
  have hinj : Function.Injective S := by
    intro i j hij
    by_contra hne
    apply M.distinct hne
    exact isTwistedConjugate_top_trans (isTwistedConjugate_top_symm (hS i))
      (hij ▸ hS j)
  have hsurj : Function.Surjective S := by
    intro s
    obtain ⟨i, hi⟩ := M.exhaustive (signedDiagonal e he1 s) (by rw [hND' s]; exact hD)
    exact ⟨i, eq_of_isTwistedConjugate_signedDiagonal σ hσ e he1 hreg
      (isTwistedConjugate_top_trans (hS i) hi)⟩
  rw [← Fintype.card_fin M.size, Fintype.card_of_bijective ⟨hinj, hsurj⟩, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

end Count

end Langlands.RealReductive.UnitaryEulerPoincare
