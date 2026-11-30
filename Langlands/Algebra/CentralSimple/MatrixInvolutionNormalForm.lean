import Langlands.Algebra.CentralSimple.MatrixSemilinearInvolution
import Mathlib.Algebra.Central.Basic

/-! # Normal form of semilinear involutions of matrix algebras over division rings -/

namespace Langlands.Algebra.CentralSimple

open Matrix

section Star

variable {D ι : Type*} [DivisionRing D] [Fintype ι]

/-- The entrywise image of a product under an additive anti-multiplicative map, transposed, is
the reversed product of the transposed images. -/
theorem transpose_map_mul (θ : D → D) (θ_add : ∀ x y, θ (x + y) = θ x + θ y)
    (θ_mul : ∀ x y, θ (x * y) = θ y * θ x) (X Y : Matrix ι ι D) :
    ((X * Y).map θ)ᵀ = (Y.map θ)ᵀ * (X.map θ)ᵀ := by
  ext i j
  simp only [transpose_apply, map_apply, mul_apply]
  have hs := map_sum (AddMonoidHom.mk' θ θ_add) (fun k => X j k * Y k i) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at hs
  rw [hs]
  simp only [θ_mul]

end Star

section Twist

variable {L D : Type*} [Field L] [DivisionRing D] [Algebra L D]

/-- For a `σ`-semilinear additive anti-endomorphism `θ₀` whose square is conjugation by `a`, with
`θ₀ a = a⁻¹`, some nonzero `b` satisfies `θ₀ b = a b`; then `x ↦ b θ₀(x) b⁻¹` is an involution. -/
theorem exists_twist_element (σ : L →+* L) (hσ : ∃ ω, σ ω ≠ ω)
    (θ₀ : D → D) (θ₀_add : ∀ x y, θ₀ (x + y) = θ₀ x + θ₀ y)
    (θ₀_mul : ∀ x y, θ₀ (x * y) = θ₀ y * θ₀ x)
    (θ₀_alg : ∀ c, θ₀ (algebraMap L D c) = algebraMap L D (σ c))
    (a : D) (ha : a ≠ 0) (hsq : ∀ x, θ₀ (θ₀ x) = a * x * a⁻¹) (hfix : θ₀ a = a⁻¹) :
    ∃ b : D, b ≠ 0 ∧ θ₀ b = a * b := by
  have h1 : θ₀ 1 = 1 := by simpa using θ₀_alg 1
  have hinv : ∀ x, x ≠ 0 → θ₀ x⁻¹ = (θ₀ x)⁻¹ := by
    intro x hx
    have : θ₀ x⁻¹ * θ₀ x = 1 := by rw [← θ₀_mul, mul_inv_cancel₀ hx, h1]
    exact eq_inv_of_mul_eq_one_left this
  have hσσ : ∀ c, σ (σ c) = c := by
    intro c
    apply (algebraMap L D).injective
    rw [← θ₀_alg, ← θ₀_alg, hsq, ← Algebra.commutes, mul_assoc, mul_inv_cancel₀ ha, mul_one]
  have hainv : θ₀ a⁻¹ = a := by rw [hinv a ha, hfix, inv_inv]
  let φ : D → D := fun x => a⁻¹ * θ₀ x
  have φ_add : ∀ x y, φ (x + y) = φ x + φ y := fun x y => by
    simp only [φ, θ₀_add, mul_add]
  have φφ : ∀ x, φ (φ x) = x := by
    intro x
    simp only [φ, θ₀_mul, hsq, hainv, mul_assoc, inv_mul_cancel₀ ha, mul_one,
      inv_mul_cancel_left₀ ha]
  have φ_smul : ∀ c x, φ (algebraMap L D c * x) = algebraMap L D (σ c) * φ x := by
    intro c x
    simp only [φ, θ₀_mul, θ₀_alg, ← Algebra.commutes, Algebra.left_comm]
  obtain ⟨ω, hω⟩ := hσ
  have key : ∃ b, b ≠ 0 ∧ φ b = b := by
    by_cases hb : 1 + φ 1 = 0
    · have hφ1 : φ 1 = -1 := eq_neg_of_add_eq_zero_right hb
      refine ⟨algebraMap L D ω + algebraMap L D (σ ω) * φ 1, ?_, ?_⟩
      · rw [hφ1, mul_neg_one, ← sub_eq_add_neg, ← map_sub]
        intro h
        apply hω
        have := (algebraMap L D).injective (h.trans (map_zero _).symm)
        exact (sub_eq_zero.1 this).symm
      · have hω' : φ (algebraMap L D ω) = algebraMap L D (σ ω) * φ 1 := by
          simpa using φ_smul ω 1
        rw [φ_add, hω', φ_smul, φφ, hσσ, mul_one, add_comm]
    · exact ⟨1 + φ 1, hb, by rw [φ_add, φφ, add_comm]⟩
  obtain ⟨b, hb0, hbφ⟩ := key
  refine ⟨b, hb0, ?_⟩
  have : a⁻¹ * θ₀ b = b := hbφ
  calc θ₀ b = a * (a⁻¹ * θ₀ b) := (mul_inv_cancel_left₀ ha _).symm
    _ = a * b := by rw [this]

end Twist

section NormalForm

variable {L D ι : Type*} [Field L] [DivisionRing D] [Algebra L D] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem scalar_mul_single (d : D) (i j : ι) [Fintype ι] :
    scalar ι d * single i j 1 = single i j d := by
  ext a b
  rw [scalar_apply, diagonal_mul]
  simp [single_apply]

private theorem single_mul_scalar (d : D) (i j : ι) :
    single i j 1 * scalar ι d = single i j d := by
  ext a b
  rw [scalar_apply, mul_diagonal]
  simp [single_apply]

private theorem transpose_map_scalar (θ : D → D) (h0 : θ 0 = 0) (d : D) :
    ((scalar ι d).map θ)ᵀ = scalar ι (θ d) := by
  ext a b
  by_cases h : a = b
  · subst h
    simp [scalar_apply]
  · simp [scalar_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h), h0]

private theorem transpose_map_conj (θ₀ : D → D) (b : D) (X : Matrix ι ι D) :
    (X.map fun x => b * θ₀ x * b⁻¹)ᵀ = scalar ι b * (X.map θ₀)ᵀ * scalar ι b⁻¹ := by
  ext i j
  simp [scalar_apply, mul_apply, diagonal, mul_assoc]

/-- **Normal form of a semilinear involution of a matrix algebra.** Let `D` be a central
division algebra over `L` and `σ` a nontrivial endomorphism of `L`. Every additive,
anti-multiplicative, involutive map `τ` of `M_ι(D)` restricting to `σ` on the scalars has the
form `τ(X) = G (X^θ)ᵀ G⁻¹` for a `σ`-semilinear involution `θ` of `D` and an invertible matrix
`G` with `(G^θ)ᵀ = G`, where `X^θ` applies `θ` entrywise. -/
theorem exists_hermitian_normalForm [Nonempty ι] [Algebra.IsCentral L D] (σ : L →+* L)
    (hσ : ∃ ω, σ ω ≠ ω)
    (τ : Matrix ι ι D → Matrix ι ι D) (τ_add : ∀ X Y, τ (X + Y) = τ X + τ Y)
    (τ_mul : ∀ X Y, τ (X * Y) = τ Y * τ X) (τ_invol : ∀ X, τ (τ X) = X)
    (τ_alg : ∀ c, τ (algebraMap L (Matrix ι ι D) c) = algebraMap L (Matrix ι ι D) (σ c)) :
    ∃ (θ : D → D) (G : (Matrix ι ι D)ˣ), (∀ x y, θ (x + y) = θ x + θ y) ∧
      (∀ x y, θ (x * y) = θ y * θ x) ∧ (∀ x, θ (θ x) = x) ∧
      (∀ c, θ (algebraMap L D c) = algebraMap L D (σ c)) ∧
      ((G : Matrix ι ι D).map θ)ᵀ = G ∧
      ∀ X, τ X = (G : Matrix ι ι D) * (X.map θ)ᵀ * ((G⁻¹ : (Matrix ι ι D)ˣ) : Matrix ι ι D) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have τ_one : τ 1 = 1 := by simpa using τ_alg 1
  have τ_zero : τ 0 = 0 := by
    have := τ_add 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have τ_sum : ∀ (s : Finset ι) (f : ι → Matrix ι ι D), τ (∑ k ∈ s, f k) = ∑ k ∈ s, τ (f k) :=
    fun s f => map_sum (AddMonoidHom.mk' τ τ_add) f s
  obtain ⟨y, z, hzy, hyz⟩ := exists_mul_eq_single_of_antiHom τ τ_add τ_mul τ_one i₀
  -- The image system of matrix units.
  let F : ι → ι → Matrix ι ι D := fun i j => τ (single j i 1)
  have FF : ∀ i j k l, F i j * F k l = if j = k then F i l else 0 := by
    intro i j k l
    simp only [F]
    rw [← τ_mul]
    split_ifs with h
    · subst h
      rw [single_mul_single_same, one_mul]
    · rw [show single l k (1 : D) * single j i 1 = 0 by simp [Ne.symm h], τ_zero]
  have FF' : ∀ i j l, F i j * F j l = F i l := by
    intro i j l
    rw [FF]
    simp
  have Fsum : ∑ i, F i i = 1 := by
    have : ∑ i, F i i = τ (∑ i, single i i (1 : D)) := (τ_sum _ _).symm
    rw [this, sum_single_one, τ_one]
  set e : Matrix ι ι D := single i₀ i₀ 1 with he
  have hf : y * z = F i₀ i₀ := hyz
  -- The conjugating matrix and its inverse.
  let U : Matrix ι ι D := ∑ i, F i i₀ * (y * single i₀ i 1)
  let U' : Matrix ι ι D := ∑ j, single j i₀ 1 * (z * F i₀ j)
  have hFU : ∀ k l, F k l * U = U * single k l 1 := by
    intro k l
    simp only [U, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single l, Finset.sum_eq_single k]
    · rw [← mul_assoc, FF', mul_assoc, mul_assoc,
        single_mul_single_same, one_mul]
    · intro i _ hik
      rw [mul_assoc, mul_assoc]
      simp [hik]
    · intro h
      exact absurd (Finset.mem_univ k) h
    · intro i _ hil
      rw [← mul_assoc, FF]
      simp [Ne.symm hil]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have hUU' : U * U' = 1 := by
    simp only [U, U', Finset.sum_mul, Finset.mul_sum]
    rw [← Fsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · calc F i i₀ * (y * single i₀ i 1) * (single i i₀ 1 * (z * F i₀ i))
          = F i i₀ * (y * (single i₀ i 1 * single i i₀ 1) * z) * F i₀ i := by
            simp only [mul_assoc]
        _ = F i i₀ * (y * z * (y * z)) * F i₀ i := by
            rw [single_mul_single_same, one_mul, ← he, ← hzy]
            simp only [mul_assoc]
        _ = F i i := by
            rw [hf]
            simp [FF]
    · intro j _ hji
      calc F j i₀ * (y * single i₀ j 1) * (single i i₀ 1 * (z * F i₀ i))
          = F j i₀ * (y * (single i₀ j 1 * single i i₀ 1) * z) * F i₀ i := by
            simp only [mul_assoc]
        _ = 0 := by simp [hji]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hU'U : U' * U = 1 := by
    simp only [U, U', Finset.sum_mul, Finset.mul_sum]
    rw [← sum_single_one (α := D) (m := ι)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · calc single j i₀ 1 * (z * F i₀ j) * (F j i₀ * (y * single i₀ j 1))
          = single j i₀ 1 * (z * (F i₀ j * F j i₀) * y) * single i₀ j 1 := by
            simp only [mul_assoc]
        _ = single j i₀ 1 * (z * y * (z * y)) * single i₀ j 1 := by
            rw [FF', ← hf]
            simp only [mul_assoc]
        _ = single j j 1 := by
            rw [hzy, he, single_mul_single_same, one_mul, single_mul_single_same, one_mul,
              single_mul_single_same, one_mul]
    · intro i _ hij
      calc single i i₀ 1 * (z * F i₀ i) * (F j i₀ * (y * single i₀ j 1))
          = single i i₀ 1 * (z * (F i₀ i * F j i₀) * y) * single i₀ j 1 := by
            simp only [mul_assoc]
        _ = 0 := by rw [FF]; simp [hij]
    · intro h
      exact absurd (Finset.mem_univ j) h
  -- The transported anti-automorphism fixing the matrix units up to transposition.
  let T : Matrix ι ι D → Matrix ι ι D := fun X => U' * τ X * U
  have T_add : ∀ X Y, T (X + Y) = T X + T Y := by
    intro X Y
    simp only [T, τ_add, mul_add, add_mul]
  have T_mul : ∀ X Y, T (X * Y) = T Y * T X := by
    intro X Y
    simp only [T, τ_mul]
    calc U' * (τ Y * τ X) * U = U' * τ Y * (U * U') * τ X * U := by
          rw [hUU', mul_one]; simp only [mul_assoc]
      _ = U' * τ Y * U * (U' * τ X * U) := by simp only [mul_assoc]
  have T_sum : ∀ (s : Finset ι) (f : ι → Matrix ι ι D), T (∑ k ∈ s, f k) = ∑ k ∈ s, T (f k) :=
    fun s f => map_sum (AddMonoidHom.mk' T T_add) f s
  have τ_eq : ∀ X, τ X = U * T X * U' := by
    intro X
    simp only [T]
    calc τ X = (U * U') * τ X * (U * U') := by rw [hUU', one_mul, mul_one]
      _ = U * (U' * τ X * U) * U' := by simp only [mul_assoc]
  have T_single : ∀ i j, T (single j i 1) = single i j 1 := by
    intro i j
    change U' * F i j * U = _
    rw [mul_assoc, hFU, ← mul_assoc, hU'U, one_mul]
  have T_alg : ∀ c, T (algebraMap L (Matrix ι ι D) c) = algebraMap L (Matrix ι ι D) (σ c) := by
    intro c
    simp only [T, τ_alg]
    rw [← Algebra.commutes, mul_assoc, hU'U, mul_one]
  -- Scalars go to scalars.
  have T_scalar : ∀ d : D, ∃ d' : D, T (scalar ι d) = scalar ι d' := by
    intro d
    have hc : ∀ i j, Commute (single i j 1) (T (scalar ι d)) := by
      intro i j
      change single i j 1 * T (scalar ι d) = T (scalar ι d) * single i j 1
      rw [← T_single i j, ← T_mul, ← T_mul, single_mul_scalar, scalar_mul_single]
    obtain ⟨d', hd'⟩ := mem_range_scalar_iff_commute_single'.mpr hc
    exact ⟨d', hd'.symm⟩
  choose θ₀ hθ₀ using T_scalar
  have θ₀_add : ∀ x x', θ₀ (x + x') = θ₀ x + θ₀ x' := by
    intro x x'
    apply (scalar ι (α := D)).injective
    rw [map_add, ← hθ₀, ← hθ₀, ← hθ₀, map_add, T_add]
  have θ₀_mul : ∀ x x', θ₀ (x * x') = θ₀ x' * θ₀ x := by
    intro x x'
    apply (scalar ι (α := D)).injective
    rw [map_mul, ← hθ₀, ← hθ₀, ← hθ₀, map_mul, T_mul]
  have θ₀_alg : ∀ c, θ₀ (algebraMap L D c) = algebraMap L D (σ c) := by
    intro c
    apply (scalar ι (α := D)).injective
    rw [← hθ₀]
    exact T_alg c
  have θ₀_zero : θ₀ 0 = 0 := by simpa using θ₀_alg 0
  -- `T` is the entrywise transpose by `θ₀`.
  have T_eq : ∀ X, T X = (X.map θ₀)ᵀ := by
    intro X
    conv_lhs => rw [matrix_eq_sum_single X]
    conv_rhs => rw [matrix_eq_sum_single (X.map θ₀)ᵀ]
    rw [T_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [T_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← scalar_mul_single, T_mul, hθ₀, T_single, single_mul_scalar]
    rfl
  -- The square of `θ₀` is inner.
  let V : Matrix ι ι D := U' * τ U
  let V' : Matrix ι ι D := τ U' * U
  have hVV' : V * V' = 1 := by
    calc V * V' = U' * (τ U * τ U') * U := by simp only [V, V', mul_assoc]
      _ = 1 := by rw [← τ_mul, hU'U, τ_one, mul_one, hU'U]
  have hV'V : V' * V = 1 := by
    calc V' * V = τ U' * (U * U') * τ U := by simp only [V, V', mul_assoc]
      _ = 1 := by rw [hUU', mul_one, ← τ_mul, hUU', τ_one]
  have TT : ∀ X, T (T X) = V * X * V' := by
    intro X
    simp only [T, V, V', τ_mul, τ_invol, mul_assoc]
  have hVc : ∀ i j, Commute (single i j 1) V := by
    intro i j
    have h := TT (single i j 1)
    rw [T_single, T_single] at h
    change single i j 1 * V = V * single i j 1
    calc single i j 1 * V = V * single i j 1 * V' * V := by
          rw [← h]
      _ = V * single i j 1 := by rw [mul_assoc, hV'V, mul_one]
  obtain ⟨v, hv⟩ := mem_range_scalar_iff_commute_single'.mpr hVc
  have hTV : T V = V' := by
    simp only [T, V, V', τ_mul, τ_invol]
    rw [← mul_assoc, hU'U, one_mul]
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    rw [← hv, zero_mul] at hVV'
    exact zero_ne_one hVV'
  have hV' : V' = scalar ι v⁻¹ := by
    calc V' = scalar ι v⁻¹ * (V * V') := by
          rw [← hv, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hv0, map_one, one_mul]
      _ = scalar ι v⁻¹ := by rw [hVV', mul_one]
  have hsq : ∀ x, θ₀ (θ₀ x) = v * x * v⁻¹ := by
    intro x
    apply (scalar ι (α := D)).injective
    rw [← hθ₀, ← hθ₀, TT, ← hv, hV', map_mul, map_mul]
  have hfix : θ₀ v = v⁻¹ := by
    apply (scalar ι (α := D)).injective
    rw [← hθ₀, hv, hTV, hV']
  -- Twist `θ₀` into an involution.
  obtain ⟨b, hb0, hθb⟩ := exists_twist_element σ hσ θ₀ θ₀_add θ₀_mul θ₀_alg v hv0 hsq hfix
  have h1 : θ₀ 1 = 1 := by simpa using θ₀_alg 1
  have hinv : ∀ x, x ≠ 0 → θ₀ x⁻¹ = (θ₀ x)⁻¹ := by
    intro x hx
    have : θ₀ x⁻¹ * θ₀ x = 1 := by rw [← θ₀_mul, mul_inv_cancel₀ hx, h1]
    exact eq_inv_of_mul_eq_one_left this
  have hθbinv : θ₀ b⁻¹ = b⁻¹ * v⁻¹ := by rw [hinv b hb0, hθb, mul_inv_rev]
  let θ : D → D := fun x => b * θ₀ x * b⁻¹
  have θ_add : ∀ x x', θ (x + x') = θ x + θ x' := by
    intro x x'
    simp only [θ, θ₀_add, mul_add, add_mul]
  have θ_mul : ∀ x x', θ (x * x') = θ x' * θ x := by
    intro x x'
    simp only [θ, θ₀_mul, mul_assoc, inv_mul_cancel_left₀ hb0]
  have θ_invol : ∀ x, θ (θ x) = x := by
    intro x
    simp only [θ, θ₀_mul, hθbinv, hsq, hθb, mul_assoc, inv_mul_cancel_left₀ hv0,
      mul_inv_cancel_left₀ hb0, mul_inv_cancel₀ hb0, mul_one]
  have θ_alg : ∀ c, θ (algebraMap L D c) = algebraMap L D (σ c) := by
    intro c
    simp only [θ, θ₀_alg]
    rw [← Algebra.commutes, mul_inv_cancel_right₀ hb0]
  have θ_zero : θ 0 = 0 := by simpa using θ_alg 0
  have hσσ : ∀ c, σ (σ c) = c := by
    intro c
    apply (algebraMap L D).injective
    rw [← θ_alg, ← θ_alg, θ_invol]
  -- The star operation of `θ`.
  let st : Matrix ι ι D → Matrix ι ι D := fun X => (X.map θ)ᵀ
  have st_mul : ∀ X Y, st (X * Y) = st Y * st X := fun X Y =>
    transpose_map_mul θ θ_add θ_mul X Y
  have st_st : ∀ X, st (st X) = X := by
    intro X
    ext i j
    simp [st, θ_invol]
  have st_alg : ∀ c, st (algebraMap L (Matrix ι ι D) c) = algebraMap L (Matrix ι ι D) (σ c) := by
    intro c
    change st (scalar ι (algebraMap L D c)) = scalar ι (algebraMap L D (σ c))
    rw [show st (scalar ι (algebraMap L D c)) = _ from transpose_map_scalar θ θ_zero _, θ_alg]
  have st_one : st 1 = 1 := by simpa using st_alg 1
  have hst : ∀ X, (X.map θ₀)ᵀ = scalar ι b⁻¹ * st X * scalar ι b := by
    intro X
    simp only [st, θ]
    rw [transpose_map_conj θ₀ b X]
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb0, map_one, one_mul]
    rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hb0, map_one, mul_one]
  -- The first Gram matrix.
  let G₁ : Matrix ι ι D := U * scalar ι b⁻¹
  let G₁' : Matrix ι ι D := scalar ι b * U'
  have hG₁ : G₁ * G₁' = 1 := by
    calc G₁ * G₁' = U * (scalar ι b⁻¹ * scalar ι b) * U' := by simp only [G₁, G₁', mul_assoc]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one, mul_one, hUU']
  have hG₁' : G₁' * G₁ = 1 := by
    calc G₁' * G₁ = scalar ι b * (U' * U) * scalar ι b⁻¹ := by simp only [G₁, G₁', mul_assoc]
      _ = 1 := by rw [hU'U, mul_one, ← map_mul, mul_inv_cancel₀ hb0, map_one]
  have τ_G₁ : ∀ X, τ X = G₁ * st X * G₁' := by
    intro X
    rw [τ_eq, T_eq, hst]
    simp only [G₁, G₁', mul_assoc]
  -- `st G₁ * G₁'` is central.
  have hstG₁ : st G₁ * st G₁' = 1 := by rw [← st_mul, hG₁', st_one]
  have hstG₁' : st G₁' * st G₁ = 1 := by rw [← st_mul, hG₁, st_one]
  let C : Matrix ι ι D := st G₁ * G₁'
  let C' : Matrix ι ι D := G₁ * st G₁'
  have hCC' : C * C' = 1 := by
    calc C * C' = st G₁ * (G₁' * G₁) * st G₁' := by simp only [C, C', mul_assoc]
      _ = 1 := by rw [hG₁', mul_one, hstG₁]
  have hC'C : C' * C = 1 := by
    calc C' * C = G₁ * (st G₁' * st G₁) * G₁' := by simp only [C, C', mul_assoc]
      _ = 1 := by rw [hstG₁', mul_one, hG₁]
  have hCc : ∀ X, X * C = C * X := by
    intro X
    have h := τ_invol X
    rw [τ_G₁, τ_G₁, st_mul (G₁ * st X) G₁', st_mul G₁ (st X), st_st] at h
    have h' : C' * X * C = X := by simpa only [C, C', mul_assoc] using h
    calc X * C = C * C' * X * C := by rw [hCC', one_mul]
      _ = C * (C' * X * C) := by simp only [mul_assoc]
      _ = C * X := by rw [h']
  obtain ⟨l, hl⟩ := mem_range_scalar_iff_commute_single'.mpr fun i j => (hCc (single i j 1))
  have hlc : l ∈ Subalgebra.center L D := by
    rw [Subalgebra.mem_center_iff]
    intro d
    apply (scalar ι (α := D)).injective
    rw [map_mul, map_mul, hl]
    exact hCc _
  obtain ⟨c₀, hc₀⟩ := (Algebra.IsCentral.mem_center_iff L).mp hlc
  have hC : C = algebraMap L (Matrix ι ι D) c₀ := by
    rw [← hl, hc₀]
    rfl
  have hstG : st G₁ = algebraMap L (Matrix ι ι D) c₀ * G₁ := by
    rw [← hC]
    simp only [C, mul_assoc, hG₁', mul_one]
  have hnorm : c₀ * σ c₀ = 1 := by
    have h := st_st G₁
    rw [hstG, st_mul, hstG, st_alg, mul_assoc, ← Algebra.commutes (σ c₀), ← mul_assoc,
      ← map_mul] at h
    have h2 : algebraMap L (Matrix ι ι D) (c₀ * σ c₀) = 1 := by
      calc algebraMap L (Matrix ι ι D) (c₀ * σ c₀)
          = algebraMap L (Matrix ι ι D) (c₀ * σ c₀) * (G₁ * G₁') := by rw [hG₁, mul_one]
        _ = 1 := by rw [← mul_assoc, h, hG₁]
    exact (algebraMap L (Matrix ι ι D)).injective (h2.trans (map_one _).symm)
  -- Rescale `G₁` by a central scalar to make it Hermitian.
  have hμ : ∃ μ : L, μ ≠ 0 ∧ c₀ * σ μ = μ := by
    by_cases hc : c₀ = -1
    · obtain ⟨ω, hω⟩ := hσ
      refine ⟨ω - σ ω, sub_ne_zero.mpr (Ne.symm hω), ?_⟩
      rw [hc, map_sub, hσσ]
      ring
    · refine ⟨1 + c₀, fun h => hc (eq_neg_of_add_eq_zero_right h), ?_⟩
      rw [map_add, map_one, mul_add, mul_one, hnorm, add_comm]
  obtain ⟨μ, hμ0, hμ⟩ := hμ
  let A := algebraMap L (Matrix ι ι D)
  have hAA : A μ * A μ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hμ0, map_one]
  have hAA' : A μ⁻¹ * A μ = 1 := by rw [← map_mul, inv_mul_cancel₀ hμ0, map_one]
  let G : (Matrix ι ι D)ˣ :=
    { val := A μ * G₁
      inv := G₁' * A μ⁻¹
      val_inv := by
        calc A μ * G₁ * (G₁' * A μ⁻¹) = A μ * (G₁ * G₁') * A μ⁻¹ := by simp only [mul_assoc]
          _ = 1 := by rw [hG₁, mul_one, hAA]
      inv_val := by
        calc G₁' * A μ⁻¹ * (A μ * G₁) = G₁' * (A μ⁻¹ * A μ) * G₁ := by simp only [mul_assoc]
          _ = 1 := by rw [hAA', mul_one, hG₁'] }
  refine ⟨θ, G, θ_add, θ_mul, θ_invol, θ_alg, ?_, fun X => ?_⟩
  · change st (A μ * G₁) = A μ * G₁
    rw [st_mul, hstG, st_alg, mul_assoc, ← Algebra.commutes (σ μ), ← mul_assoc, ← map_mul, hμ]
  · change τ X = A μ * G₁ * st X * (G₁' * A μ⁻¹)
    rw [τ_G₁]
    have hcomm : ∀ M : Matrix ι ι D, A μ⁻¹ * M = M * A μ⁻¹ := fun M => Algebra.commutes _ _
    calc G₁ * st X * G₁' = A μ * A μ⁻¹ * (G₁ * st X * G₁') := by rw [hAA, one_mul]
      _ = A μ * (A μ⁻¹ * (G₁ * st X * G₁')) := by rw [mul_assoc]
      _ = A μ * G₁ * st X * (G₁' * A μ⁻¹) := by rw [hcomm]; simp only [mul_assoc]

end NormalForm

end Langlands.Algebra.CentralSimple
