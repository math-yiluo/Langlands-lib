import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacters

/-!
# The complex components of the root characters

Let `ω` be a quasicharacter of `kpPowerCenterPreimage D c` with real exponent `l` and let `χ` be
its root character for the root `(i, j)`. Since `χ(x) = ω(m^n [m, m']^{n(n-1)/2})` with the
element over the diagonal matrix `α^∨(x)^n`, the exponent gives `|χ(x)| = ‖x‖^{n(l_i - l_j)}`.

At a complex place `v`, where the local idele norm is `|z|²`, a component of the form
`(z/|z|)^d |z|_ℂ^a` therefore has `Re a = n(l_i - l_j)`. If `ω` is exceptional and `(i, i + 1)`
is a simple root, then `χ = ‖·‖`, and the component `(z/|z|)^d |z|_ℂ^a` is `|z|_ℂ`, so `d = 0` and
`a = 1`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u w

section Complex

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}

omit [IsTotallyComplex K] in
/-- The component of a Hecke character at an infinite place is its value on the idele with that
component. -/
theorem HeckeCharacter.infiniteComponent_eq_onIdeles (χ : HeckeCharacter K)
    (v : NumberField.InfinitePlace K) (z : (InfiniteCompletion K v)ˣ) :
    χ.infiniteComponent v z = χ.onIdeles (infiniteIdeleInclusion K v z) := rfl

/-- The norm of the character `(z/|z|)^d |z|_ℂ^a` of `ℂˣ` is `|z|_ℂ^{Re a}`. -/
theorem norm_kpComplexCharacter_eq_normSq_rpow (d : ℤ) (a : ℂ) (z : ℂˣ) :
    ‖kpComplexCharacter d a z‖ = (‖(z : ℂ)‖ ^ 2) ^ a.re := by
  have hz : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z.ne_zero
  unfold kpComplexCharacter
  rw [norm_mul, norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self hz, one_zpow, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]

/-- The complex number corresponding to a unit of the completion at a complex place. -/
abbrev kpComplexPlaceUnit (v : NumberField.InfinitePlace K) (z : (InfiniteCompletion K v)ˣ) : ℂˣ :=
  Units.mapEquiv
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v)).toMulEquiv
    z

omit [NumberField K] in
/-- The identification of the completion at a complex place with `ℂ` preserves norms. -/
theorem norm_kpComplexPlaceUnit (v : NumberField.InfinitePlace K) (z : (InfiniteCompletion K v)ˣ) :
    ‖((kpComplexPlaceUnit v z : ℂˣ) : ℂ)‖ = ‖(z : InfiniteCompletion K v)‖ := by
  change ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v)
    (z : InfiniteCompletion K v)‖ = _
  rw [InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
  exact (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
    (map_zero _) _

omit [NumberField K] in
/-- Every complex unit comes from a unit of the completion at a complex place. -/
theorem exists_kpComplexPlaceUnit (v : NumberField.InfinitePlace K) (w : ℂˣ) :
    ∃ z : (InfiniteCompletion K v)ˣ, kpComplexPlaceUnit v z = w :=
  ⟨(Units.mapEquiv (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (IsTotallyComplex.isComplex v)).toMulEquiv).symm w, MulEquiv.apply_symm_apply _ w⟩

/-- **The real part of the complex exponent.** If the component at the complex place `v` of the
root character of `(i, j)`, `i ≠ j`, of a quasicharacter with real exponent `l` is
`(z/|z|)^d |z|_ℂ^a`, then `Re a = n(l_i - l_j)`. -/
theorem IsKPRootPowerHeckeCharacter.re_eq_of_infiniteComponent
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ} (hl : IsKPEisensteinExponent D c ω l)
    {i j : Fin r} (hij : i ≠ j) {χ : HeckeCharacter K}
    (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ) {v : NumberField.InfinitePlace K} {d : ℤ} {a : ℂ}
    (hv : ∀ z : (InfiniteCompletion K v)ˣ,
      ((χ.infiniteComponent v z : ℂˣ) : ℂ) = kpComplexCharacter d a (kpComplexPlaceUnit v z)) :
    a.re = (n : ℝ) * (l i - l j) := by
  obtain ⟨z, hz⟩ := exists_kpComplexPlaceUnit v (Units.mk0 (2 : ℂ) two_ne_zero)
  have h := congrArg norm (hv z)
  rw [norm_kpComplexCharacter_eq_normSq_rpow, HeckeCharacter.infiniteComponent_eq_onIdeles,
    hχ.norm_onIdeles hl hij, IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion,
    (IsTotallyComplex.isComplex v).mult_eq_two, ← norm_kpComplexPlaceUnit v z, hz] at h
  have h2 : ‖((Units.mk0 (2 : ℂ) two_ne_zero : ℂˣ) : ℂ)‖ ^ 2 = 4 := by
    simp only [Units.val_mk0, Complex.norm_ofNat]
    norm_num
  rw [h2] at h
  have := congrArg Real.log h
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at this
  have hlog : Real.log 4 ≠ 0 := by
    rw [Real.log_ne_zero]
    norm_num
  exact (mul_right_cancel₀ hlog this).symm

/-- **The exceptional components.** If `ω` is exceptional, `(i, j)` is a simple root and the
component at the complex place `v` of the root character of `(i, j)` is `(z/|z|)^d |z|_ℂ^a`, then
`d = 0` and `a = 1`. -/
theorem IsKPAdelicExceptionalCharacter.eq_of_infiniteComponent
    {ω : kpPowerCenterPreimage D c →* ℂˣ} (hω : IsKPAdelicExceptionalCharacter D c ω)
    {i j : Fin r} (hij : j.val = i.val + 1) {χ : HeckeCharacter K}
    (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ) {v : NumberField.InfinitePlace K} {d : ℤ} {a : ℂ}
    (hv : ∀ z : (InfiniteCompletion K v)ˣ,
      ((χ.infiniteComponent v z : ℂˣ) : ℂ) = kpComplexCharacter d a (kpComplexPlaceUnit v z)) :
    d = 0 ∧ a = 1 := by
  -- the component is `|z|_ℂ`
  have hval : ∀ w : ℂˣ, kpComplexCharacter d a w = ((‖(w : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    intro w
    obtain ⟨z, rfl⟩ := exists_kpComplexPlaceUnit v w
    rw [← hv z, HeckeCharacter.infiniteComponent_eq_onIdeles,
      hω.rootCharacter_eq hij hχ, IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion,
      (IsTotallyComplex.isComplex v).mult_eq_two, ← norm_kpComplexPlaceUnit v z]
  have hd : d = 0 := by
    by_contra hd
    let w : ℂˣ := Units.mk0 (Complex.exp (Real.pi / d * Complex.I)) (Complex.exp_ne_zero _)
    have hw : ‖(w : ℂ)‖ = 1 := by
      simp only [w, Units.val_mk0, Complex.norm_exp, Complex.mul_re, Complex.I_re,
        Complex.I_im, mul_zero, mul_one]
      rw [show ((Real.pi : ℂ) / (d : ℂ)).im = 0 by
        rw [show ((Real.pi : ℂ) / (d : ℂ)) = ((Real.pi / d : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_im _]
      simp
    have h := hval w
    unfold kpComplexCharacter at h
    rw [hw] at h
    simp only [Complex.ofReal_one, div_one, one_pow, Complex.one_cpow, mul_one] at h
    have hpow : (w : ℂ) ^ d = -1 := by
      simp only [w, Units.val_mk0]
      rw [← Complex.exp_int_mul]
      have : (d : ℂ) * ((Real.pi : ℂ) / (d : ℂ) * Complex.I) = Real.pi * Complex.I := by
        field_simp
      rw [this, Complex.exp_pi_mul_I]
    rw [hpow] at h
    norm_num at h
  subst hd
  refine ⟨rfl, ?_⟩
  -- `y^a = y` for every `y > 0`
  have hy : ∀ t : ℝ, Complex.exp ((a - 1) * t) = 1 := by
    intro t
    let w : ℂˣ := Units.mk0 (Real.exp (t / 2) : ℂ) (by exact_mod_cast (Real.exp_pos _).ne')
    have h := hval w
    unfold kpComplexCharacter at h
    have hn : ‖(w : ℂ)‖ ^ 2 = Real.exp t := by
      simp only [w, Units.val_mk0, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [zpow_zero, one_mul, hn, Complex.ofReal_exp] at h
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simp [Real.pi_pos])
      (by simp [Real.pi_pos.le])] at h
    rw [sub_mul, one_mul, Complex.exp_sub, mul_comm, h, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by simpa using hy 1)
  by_contra ha
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply ha
    simpa [sub_eq_zero] using hm
  have h := hy (1 / (2 * m))
  rw [show (a - 1) * ((1 / (2 * m) : ℝ) : ℂ) = Real.pi * Complex.I by
    rw [show a - 1 = (a - 1) * ((1 : ℝ) : ℂ) by simp, hm]
    push_cast
    field_simp, Complex.exp_pi_mul_I] at h
  norm_num at h

/-- **The real parts of the complex parameters.** If the components at the complex places of the
root characters `χ i j` are `(z/|z|)^{n(k_{v,i} - k_{v,j})} |z|_ℂ^{n(s_{v,i} - s_{v,j})}` for
`i < j`, then `Re(s_{v,i} - s_{v,j}) = l_i - l_j`. -/
theorem IsKPEisensteinExponent.re_sub_of_infiniteComponent
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ} (hl : IsKPEisensteinExponent D c ω l)
    {χ : Fin r → Fin r → HeckeCharacter K}
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    {k : NumberField.InfinitePlace K → Fin r → ℤ} {s : NumberField.InfinitePlace K → Fin r → ℂ}
    (hk : ∀ i j : Fin r, i < j →
      ∀ (v : NumberField.InfinitePlace K) (z : (InfiniteCompletion K v)ˣ),
        ((χ i j).infiniteComponent v z : ℂ) =
          kpComplexCharacter ((n : ℤ) * (k v i - k v j)) ((n : ℂ) * (s v i - s v j))
            (kpComplexPlaceUnit v z))
    (v : NumberField.InfinitePlace K) {i j : Fin r} (hij : i < j) :
    (s v i - s v j).re = l i - l j := by
  have h := (hχ i j hij).re_eq_of_infiniteComponent hl hij.ne (hk i j hij v)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
  exact mul_left_cancel₀ hn h

/-- **The complex parameters at an exceptional character.** If `ω` is exceptional and the
components at the complex places of the root characters `χ i j` are
`(z/|z|)^{n(k_{v,i} - k_{v,j})} |z|_ℂ^{n(s_{v,i} - s_{v,j})}` for `i < j`, then for `i ≤ j`,
`k_{v,i} = k_{v,j}` and `n(s_{v,i} - s_{v,j}) = j - i`. -/
theorem IsKPAdelicExceptionalCharacter.eq_of_infiniteComponents
    {ω : kpPowerCenterPreimage D c →* ℂˣ} (hω : IsKPAdelicExceptionalCharacter D c ω)
    {χ : Fin r → Fin r → HeckeCharacter K}
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    {k : NumberField.InfinitePlace K → Fin r → ℤ} {s : NumberField.InfinitePlace K → Fin r → ℂ}
    (hk : ∀ i j : Fin r, i < j →
      ∀ (v : NumberField.InfinitePlace K) (z : (InfiniteCompletion K v)ˣ),
        ((χ i j).infiniteComponent v z : ℂ) =
          kpComplexCharacter ((n : ℤ) * (k v i - k v j)) ((n : ℂ) * (s v i - s v j))
            (kpComplexPlaceUnit v z))
    (v : NumberField.InfinitePlace K) {i j : Fin r} (hij : i ≤ j) :
    k v i = k v j ∧ (n : ℂ) * (s v i - s v j) = (j.val : ℂ) - i.val := by
  obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
  induction d generalizing j with
  | zero =>
    have : j = i := Fin.ext (by omega)
    subst this
    simp
  | succ d ih =>
    have hjm : j.val - 1 < r := by omega
    let j' : Fin r := ⟨j.val - 1, hjm⟩
    obtain ⟨h1k, h1s⟩ := ih (j := j') (by change i.val ≤ j.val - 1; omega)
      (by change j.val - 1 = _; omega)
    have hj'j : j' < j := by change j.val - 1 < j.val; omega
    obtain ⟨h2k, h2s⟩ := hω.eq_of_infiniteComponent (i := j') (j := j)
      (by change j.val = j.val - 1 + 1; omega) (hχ j' j hj'j) (hk j' j hj'j v)
    have hn : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne n)
    have h2k' : k v j' = k v j := sub_eq_zero.mp ((mul_eq_zero.mp h2k).resolve_left hn)
    refine ⟨h1k.trans h2k', ?_⟩
    have hj' : ((j'.val : ℕ) : ℂ) = (j.val : ℂ) - 1 := by
      change ((j.val - 1 : ℕ) : ℂ) = _
      rw [Nat.cast_sub (by omega)]
      simp
    calc (n : ℂ) * (s v i - s v j) = n * (s v i - s v j') + n * (s v j' - s v j) := by ring
      _ = _ := by rw [h1s, h2s, hj']; ring

end Complex

end Langlands.KazhdanPatterson
