import Langlands.BaseChange.Unitary.SimilitudeRegularClasses

/-! # The multiplier image of unramified unitary similitude groups

For a similitude model `C` over the multiplier algebra `S` with coefficient algebra
`M = ∏_w B_w` and conjugation `m ↦ m̄`, every multiplier is attained when `n` is even, by
an antidiagonal-adapted diagonal similitude. When `n` is odd the multipliers are exactly
the scalars `t` with `t = m · m̄` for a unit `m` of `M`: diagonal similitudes give every such
`t`, and conversely the determinant `d` of a similitude with multiplier `t` satisfies
`d · d̄ = t ^ n`, so `t = m · m̄` for `m = d · t ^ (-(n - 1) / 2)`. Membership in this norm
image is checked on the fixed factors `w = w̄` of the coefficient algebra. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u v r

/-- A coordinate of a dependent function transported along an equality of indices. -/
theorem ringEquiv_cast_pi_apply {ι : Type*} {R : ι → Type*} [∀ i, Mul (R i)] [∀ i, Add (R i)]
    (x : ∀ i, R i) {i j : ι} (h : i = j) : RingEquiv.cast h (x i) = x j := by
  subst h
  rfl

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

/-- The coefficient norm `m ↦ m · m̄` on units of the coefficient algebra. -/
def coefficientNorm : C.Mˣ →* C.Mˣ :=
  MonoidHom.id C.Mˣ * Units.map C.unitary.coefficientConjugation.toMonoidHom

/-- The multipliers whose scalar is a coefficient norm `m · m̄`. -/
def normImage : Subgroup Sˣ :=
  C.coefficientNorm.range.comap (Units.map C.scalar.toMonoidHom)

theorem mem_normImage_iff (t : Sˣ) : t ∈ C.normImage ↔
    ∃ m : C.Mˣ, (m : C.M) * C.unitary.coefficientConjugation m = C.scalar t := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, congrArg Units.val hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, Units.ext hm⟩

theorem coefficientConjugation_scalar (s : S) :
    C.unitary.coefficientConjugation (C.scalar s) = C.scalar s :=
  (C.fixedCoefficients (C.scalar s)).2 ⟨s, rfl⟩

/-- Diagonal matrices with unit coefficients. -/
def diagonalUnits : (Fin n → C.Mˣ) →* C.H :=
  (Units.map (C.unitary.matrixCoordinates.toRingHom.comp
    (Matrix.diagonalRingHom (Fin n) C.M)).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

theorem diagonalUnits_apply (d : Fin n → C.Mˣ) (w : C.unitary.W) :
    (C.diagonalUnits d : C.unitary.R) w = Matrix.diagonal fun k => (d k : C.M) w := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [diagonalUnits, UnramifiedUnitaryDatum.matrixCoordinates]
  · simp [diagonalUnits, UnramifiedUnitaryDatum.matrixCoordinates, h]

private theorem form_apply (w : C.unitary.W) (i j : Fin n) :
    (C.unitary.form w).val i j = if i.rev = j then 1 else 0 := by
  rw [← C.standardForm w i j]
  rfl

private theorem scalarMatrix_eq_diagonal (s : S) (w : C.unitary.W) :
    C.scalarMatrix s w = Matrix.diagonal fun _ => C.scalar s w := by
  ext i j
  rw [C.scalarMatrix_apply, Matrix.diagonal_apply]

/-- A diagonal matrix whose coefficients satisfy `d_k · d̄_{n-1-k} = t` is a similitude with
multiplier `t` for the antidiagonal form. -/
theorem diagonalUnits_mem_similitudes (t : Sˣ) (d : Fin n → C.Mˣ)
    (hd : ∀ k, (d k : C.M) * C.unitary.coefficientConjugation (d k.rev) = C.scalar t) :
    (C.diagonalUnits d, t) ∈ C.adjoint.similitudes := by
  rw [C.adjoint.mem_similitudes_iff]
  funext w
  change (C.diagonalUnits d : C.unitary.R) w * C.unitary.involution (C.diagonalUnits d) w =
    C.scalarMatrix t w
  rw [C.unitary.involution_apply, ← mul_assoc, ← mul_assoc]
  have hc : C.unitary.conjugateTranspose (C.diagonalUnits d : C.unitary.R) w =
      Matrix.diagonal fun k => C.unitary.c w ((d k : C.M) (C.unitary.bar w)) := by
    ext i j
    rw [UnramifiedUnitaryDatum.conjugateTranspose_apply, C.diagonalUnits_apply,
      Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  have hmain : (C.diagonalUnits d : C.unitary.R) w * (C.unitary.form w).val *
      C.unitary.conjugateTranspose (C.diagonalUnits d : C.unitary.R) w =
        C.scalarMatrix t w * (C.unitary.form w).val := by
    rw [hc, C.diagonalUnits_apply, C.scalarMatrix_eq_diagonal]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul, C.form_apply]
    by_cases h : i.rev = j
    · subst h
      have := congrFun (hd i) w
      simp only [ite_true, mul_one]
      exact this
    · simp [h]
  rw [hmain, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- A multiplier is attained when its scalar is a norm at the middle index of odd rank. -/
theorem mem_range_multiplier_of_middle (t : Sˣ) (m : C.Mˣ)
    (hm : ∀ k : Fin n, k.rev = k →
      (m : C.M) * C.unitary.coefficientConjugation m = C.scalar t) :
    t ∈ C.multiplier.range := by
  classical
  let u : C.Mˣ := Units.map C.scalar.toMonoidHom t
  let d : Fin n → C.Mˣ := fun k => if k < k.rev then u else if k.rev = k then m else 1
  have hconj1 : C.unitary.coefficientConjugation (1 : C.M) = 1 := map_one _
  have hd : ∀ k, (d k : C.M) * C.unitary.coefficientConjugation (d k.rev) = C.scalar t := by
    intro k
    have hrr : k.rev.rev = k := Fin.rev_rev k
    by_cases hk : k < k.rev
    · have h1 : ¬ k.rev < k.rev.rev := by rw [hrr]; exact lt_asymm hk
      have h2 : ¬ k.rev.rev = k.rev := by rw [hrr]; exact ne_of_lt hk
      simp only [d, ite_eq_left hk, ite_eq_right h1, ite_eq_right h2, Units.val_one, hconj1, mul_one]
      rfl
    · by_cases hk' : k.rev = k
      · have h1 : ¬ k.rev < k.rev.rev := by rw [hrr, hk']; exact lt_irrefl k
        have h2 : k.rev.rev = k.rev := by rw [hrr, hk']
        simp only [d, ite_eq_right hk, ite_eq_left hk', ite_eq_right h1, ite_eq_left h2]
        exact hm k hk'
      · have h1 : k.rev < k.rev.rev := by
          rw [hrr]
          exact lt_of_le_of_ne (not_lt.mp hk) hk'
        simp only [d, ite_eq_right hk, ite_eq_right hk', ite_eq_left h1, Units.val_one, one_mul]
        exact C.coefficientConjugation_scalar t
  exact ⟨⟨(C.diagonalUnits d, t), C.diagonalUnits_mem_similitudes t d hd⟩, rfl⟩

theorem normImage_le_range_multiplier : C.normImage ≤ C.multiplier.range := by
  intro t ht
  obtain ⟨m, hm⟩ := (C.mem_normImage_iff t).1 ht
  exact C.mem_range_multiplier_of_middle t m fun _ _ => hm

theorem range_multiplier_eq_top_of_even (hn : Even n) : C.multiplier.range = ⊤ := by
  refine eq_top_iff.2 fun t _ => C.mem_range_multiplier_of_middle t 1 fun k hk => ?_
  exfalso
  have h := congrArg Fin.val hk
  rw [Fin.val_rev] at h
  obtain ⟨j, rfl⟩ := hn
  have := k.isLt
  omega

theorem range_multiplier_le_normImage_of_odd (hn : Odd n) :
    C.multiplier.range ≤ C.normImage := by
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk⟩ := hn
  have h : C.determinant g * Units.map C.unitary.coefficientConjugation.toMonoidHom
      (C.determinant g) = (Units.map C.scalar.toMonoidHom (C.multiplier g)) ^ n :=
    (C.cocentreProjection g).property
  set u : C.Mˣ := Units.map C.scalar.toMonoidHom (C.multiplier g)
  have hu : Units.map C.unitary.coefficientConjugation.toMonoidHom u = u :=
    Units.ext (C.coefficientConjugation_scalar _)
  refine ⟨C.determinant g * u⁻¹ ^ k, ?_⟩
  change C.determinant g * u⁻¹ ^ k *
    Units.map C.unitary.coefficientConjugation.toMonoidHom (C.determinant g * u⁻¹ ^ k) = u
  have hn' : u ^ n = u ^ (k + k) * u := by
    rw [← pow_succ]
    congr 1
    omega
  rw [map_mul, map_pow, map_inv, hu, mul_mul_mul_comm, h, ← pow_add, inv_pow, hn',
    mul_right_comm, mul_inv_cancel, one_mul]

theorem range_multiplier_eq_normImage_of_odd (hn : Odd n) :
    C.multiplier.range = C.normImage :=
  le_antisymm (C.range_multiplier_le_normImage_of_odd hn) C.normImage_le_range_multiplier

/-- The norm image is described by norms from the quadratic fixed factors: the exchanged
pairs of factors impose no condition. -/
theorem mem_normImage_iff_forall_fixed (t : Sˣ) : t ∈ C.normImage ↔
    ∀ (w : C.unitary.W) (h : C.unitary.bar w = w), ∃ y : (C.unitary.B w)ˣ,
      (y : C.unitary.B w) * C.unitary.fixedConj w h y = C.scalar t w := by
  classical
  rw [C.mem_normImage_iff]
  constructor
  · rintro ⟨m, hm⟩ w h
    refine ⟨Units.map (Pi.evalMonoidHom C.unitary.B w) m, ?_⟩
    have hw := congrFun hm w
    change (m : C.M) w * C.unitary.c w ((m : C.M) (C.unitary.bar w)) = _ at hw
    change (m : C.M) w * C.unitary.c w (RingEquiv.cast h.symm ((m : C.M) w)) = _
    rw [ringEquiv_cast_pi_apply]
    exact hw
  · intro hy
    choose y hy using hy
    let _ : LinearOrder C.unitary.W :=
      LinearOrder.lift' (Finite.equivFin C.unitary.W) (Finite.equivFin C.unitary.W).injective
    let u : C.Mˣ := Units.map C.scalar.toMonoidHom t
    let e : ∀ w, (C.unitary.B w)ˣ := fun w =>
      if h : C.unitary.bar w = w then y w h
      else if w < C.unitary.bar w then Units.map (Pi.evalMonoidHom C.unitary.B w) u else 1
    refine ⟨MulEquiv.piUnits.symm e, ?_⟩
    have he : ∀ w, ((MulEquiv.piUnits.symm e : C.Mˣ) : C.M) w = (e w : C.unitary.B w) :=
      fun _ => rfl
    funext w
    change ((MulEquiv.piUnits.symm e : C.Mˣ) : C.M) w * C.unitary.c w
      (((MulEquiv.piUnits.symm e : C.Mˣ) : C.M) (C.unitary.bar w)) = C.scalar t w
    have hbb : C.unitary.bar (C.unitary.bar w) = w := C.unitary.bar_involutive w
    by_cases h : C.unitary.bar w = w
    · rw [← ringEquiv_cast_pi_apply (R := C.unitary.B)
        ((MulEquiv.piUnits.symm e : C.Mˣ) : C.M) h.symm, he]
      simp only [e, dite_eq_left h]
      exact hy w h
    · have h' : ¬ C.unitary.bar (C.unitary.bar w) = C.unitary.bar w := by
        rw [hbb]; exact Ne.symm h
      rw [he, he]
      by_cases hw : w < C.unitary.bar w
      · have h1 : ¬ C.unitary.bar w < C.unitary.bar (C.unitary.bar w) := by
          rw [hbb]; exact lt_asymm hw
        simp only [e, dite_eq_right h, dite_eq_right h', ite_eq_left hw, ite_eq_right h1, Units.val_one, map_one,
          mul_one]
        rfl
      · have h1 : C.unitary.bar w < C.unitary.bar (C.unitary.bar w) := by
          rw [hbb]
          exact lt_of_le_of_ne (not_lt.mp hw) h
        simp only [e, dite_eq_right h, dite_eq_right h', ite_eq_right hw, ite_eq_left h1, Units.val_one, one_mul]
        exact congrFun (C.coefficientConjugation_scalar t) w

end SimilitudeModel

end Langlands.BaseChange.Unitary
