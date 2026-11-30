import Langlands.Algebra.CentralSimple.HyperbolicLocalSolution
import Langlands.Algebra.CentralSimple.LandherrNonsplitLocal
import Langlands.Shimura.Unitary.LocalHermitianWitt

/-! # Symmetric units of the form `x τ(x)` at a nonsplit completion -/

noncomputable section

namespace Langlands.CentralSimple

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root Landherr
  Langlands.Shimura.FiniteUnitary
open scoped TensorProduct

universe u v

section Twist

variable {F : Type u} {B : Type v} [CommRing F] [Ring B] [Algebra F B]

/-- If `τ b * y = y * τ₀ b` for all `b`, the same relation holds after extending scalars. -/
theorem baseChange_mul_of_twist (τ₀ τ : FirstKindInvolution F B) (y : B)
    (h : ∀ b, τ b * y = y * τ₀ b) (k : Type v) [CommRing k] [Algebra F k] (z : k ⊗[F] B) :
    τ.baseChange k z * ((1 : k) ⊗ₜ[F] y) = ((1 : k) ⊗ₜ[F] y) * τ₀.baseChange k z := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [FirstKindInvolution.map_add, FirstKindInvolution.map_add, add_mul,
      mul_add, hz, hz']
  | tmul a b =>
    rw [FirstKindInvolution.baseChange_tmul, FirstKindInvolution.baseChange_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      h]

end Twist

section HalfIdempotent

variable {L : Type*} [Ring L] (n : ℕ)

/-- The diagonal idempotent of `M_n(L)` projecting onto the first `n / 2` coordinates. -/
def halfIdempotent : Matrix (Fin n) (Fin n) L :=
  Matrix.diagonal fun i => if (i : ℕ) < n / 2 then 1 else 0

/-- The complementary diagonal idempotent of `M_n(L)`. -/
def halfComplement : Matrix (Fin n) (Fin n) L :=
  Matrix.diagonal fun i => if (i : ℕ) < n / 2 then 0 else 1

theorem halfIdempotent_mul_self :
    halfIdempotent n * halfIdempotent n = (halfIdempotent n : Matrix (Fin n) (Fin n) L) := by
  rw [halfIdempotent, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

theorem one_sub_halfIdempotent :
    1 - halfIdempotent n = (halfComplement n : Matrix (Fin n) (Fin n) L) := by
  ext i j
  rw [halfIdempotent, halfComplement, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    split_ifs <;> simp
  · simp [h]

end HalfIdempotent

section HalfIdempotentField

variable {L : Type u} [Field L] (c : L →+* L) (n : ℕ)

theorem ct_mul_matrix {m : ℕ} (X Y : Matrix (Fin m) (Fin m) L) :
    Landherr.ct c (X * Y) = Landherr.ct c Y * Landherr.ct c X := by
  simp only [Landherr.ct, Matrix.map_mul, Matrix.transpose_mul]

theorem ct_one_matrix {m : ℕ} : Landherr.ct c (1 : Matrix (Fin m) (Fin m) L) = 1 := by
  simp only [Landherr.ct, Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]

theorem ct_halfIdempotent :
    Landherr.ct c (halfIdempotent n) = (halfIdempotent n : Matrix (Fin n) (Fin n) L) := by
  ext i j
  rw [Landherr.ct_apply, halfIdempotent, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    split_ifs <;> simp
  · simp [h, Ne.symm h]

/-- For even `n`, the antidiagonal matrix exchanges the two halves of the coordinates. -/
theorem maxWittGram_mul_halfIdempotent (hn : Even n) :
    maxWittGram L n * halfIdempotent n = halfComplement n * maxWittGram L n := by
  obtain ⟨k, rfl⟩ := hn
  ext i j
  rw [halfIdempotent, halfComplement, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [maxWittGram]
  by_cases h : i.rev = j
  · subst h
    have h1 := i.isLt
    have h2 : (i.rev : ℕ) = k + k - (i + 1) := Fin.val_rev i
    have h3 : (k + k) / 2 = k := by omega
    rw [h3]
    by_cases h4 : (i : ℕ) < k
    · simp [h4]
      omega
    · simp [h4]
      omega
  · simp [h]

variable {n}

/-- Let `P` and `H` be invertible with `ct P * H * P = J`, the antidiagonal matrix, for even
`n`. Then `X = P D P⁻¹`, with `D` the diagonal half idempotent, is an idempotent with
`H⁻¹ ct(X) H = 1 - X`, and the invertible matrix `P J P⁻¹` conjugates `X` to `1 - X`. -/
theorem hyperbolic_conj_of_congruence (hn : Even n) (P H : (Matrix (Fin n) (Fin n) L)ˣ)
    (hP : Landherr.ct c (P : Matrix (Fin n) (Fin n) L) * (H : Matrix (Fin n) (Fin n) L) *
      (P : Matrix (Fin n) (Fin n) L) = maxWittGram L n) :
    (P : Matrix (Fin n) (Fin n) L) * halfIdempotent n * (↑P⁻¹ : Matrix (Fin n) (Fin n) L) *
        ((P : Matrix (Fin n) (Fin n) L) * halfIdempotent n * (↑P⁻¹ : Matrix (Fin n) (Fin n) L)) =
      (P : Matrix (Fin n) (Fin n) L) * halfIdempotent n * (↑P⁻¹ : Matrix (Fin n) (Fin n) L) ∧
    (↑H⁻¹ : Matrix (Fin n) (Fin n) L) *
        Landherr.ct c ((P : Matrix (Fin n) (Fin n) L) * halfIdempotent n *
          (↑P⁻¹ : Matrix (Fin n) (Fin n) L)) *
        (H : Matrix (Fin n) (Fin n) L) =
      1 - (P : Matrix (Fin n) (Fin n) L) * halfIdempotent n * (↑P⁻¹ : Matrix (Fin n) (Fin n) L) ∧
    (P : Matrix (Fin n) (Fin n) L) * maxWittGram L n * (↑P⁻¹ : Matrix (Fin n) (Fin n) L) *
        ((P : Matrix (Fin n) (Fin n) L) * halfIdempotent n * (↑P⁻¹ : Matrix (Fin n) (Fin n) L)) =
      (1 - (P : Matrix (Fin n) (Fin n) L) * halfIdempotent n * (↑P⁻¹ : Matrix (Fin n) (Fin n) L)) *
        ((P : Matrix (Fin n) (Fin n) L) * maxWittGram L n * (↑P⁻¹ : Matrix (Fin n) (Fin n) L)) := by
  set p : Matrix (Fin n) (Fin n) L := (P : Matrix (Fin n) (Fin n) L)
  set pi : Matrix (Fin n) (Fin n) L := ↑P⁻¹
  set h : Matrix (Fin n) (Fin n) L := (H : Matrix (Fin n) (Fin n) L)
  set hi : Matrix (Fin n) (Fin n) L := ↑H⁻¹
  set J := maxWittGram L n
  set D : Matrix (Fin n) (Fin n) L := halfIdempotent n
  set D' : Matrix (Fin n) (Fin n) L := halfComplement n
  have hppi : p * pi = 1 := Units.mul_inv P
  have hpip : pi * p = 1 := Units.inv_mul P
  have hhhi : h * hi = 1 := Units.mul_inv H
  have hhih : hi * h = 1 := Units.inv_mul H
  have hJJ : J * J = 1 := maxWittGram_sq n
  have hJD : J * D = D' * J := maxWittGram_mul_halfIdempotent n hn
  have hqiq : Landherr.ct c pi * Landherr.ct c p = 1 := by
    rw [← ct_mul_matrix, hppi, ct_one_matrix]
  have hqh : Landherr.ct c p * h = J * pi := by
    calc Landherr.ct c p * h = Landherr.ct c p * h * (p * pi) := by rw [hppi, mul_one]
      _ = J * pi := by rw [← hP]; simp only [mul_assoc]
  have hhq : hi * Landherr.ct c pi = p * J := by
    calc hi * Landherr.ct c pi = hi * Landherr.ct c pi * (Landherr.ct c p * h * p * J) := by
          rw [hP, hJJ, mul_one]
      _ = hi * (Landherr.ct c pi * Landherr.ct c p) * h * p * J := by simp only [mul_assoc]
      _ = p * J := by rw [hqiq, mul_one, hhih, one_mul]
  have hDD : D * D = D := halfIdempotent_mul_self n
  have hD' : D' = 1 - D := (one_sub_halfIdempotent n).symm
  have hctD : Landherr.ct c D = D := ct_halfIdempotent c n
  have hp1 : p * D' * pi = 1 - p * D * pi := by
    rw [hD', mul_sub, sub_mul, mul_one, hppi]
  refine ⟨?_, ?_, ?_⟩
  · calc p * D * pi * (p * D * pi) = p * D * (pi * p) * D * pi := by simp only [mul_assoc]
      _ = p * (D * D) * pi := by rw [hpip, mul_one, mul_assoc p D D]
      _ = p * D * pi := by rw [hDD]
  · calc hi * Landherr.ct c (p * D * pi) * h =
          (hi * Landherr.ct c pi) * D * (Landherr.ct c p * h) := by
          rw [ct_mul_matrix, ct_mul_matrix, hctD]; simp only [mul_assoc]
      _ = p * J * D * (J * pi) := by rw [hhq, hqh]
      _ = p * (J * D) * J * pi := by simp only [mul_assoc]
      _ = p * D' * (J * J) * pi := by rw [hJD]; simp only [mul_assoc]
      _ = 1 - p * D * pi := by rw [hJJ, mul_one, hp1]
  · calc p * J * pi * (p * D * pi) = p * J * (pi * p) * D * pi := by simp only [mul_assoc]
      _ = p * (J * D) * pi := by rw [hpip, mul_one]; simp only [mul_assoc]
      _ = p * D' * (pi * p) * J * pi := by rw [hJD, hpip, mul_one]; simp only [mul_assoc]
      _ = (1 - p * D * pi) * (p * J * pi) := by rw [← hp1]; simp only [mul_assoc]

end HalfIdempotentField

section Nonsplit

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero F]
  (B : Type u) [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
  (K : Type u) [Field K] [Algebra F K] [Fact (¬ IsSquare (algebraMap F K (skewSq F E)))]

attribute [local instance] nonsplitAlgebra nonsplit_isScalarTower nonsplit_smulCommClass

/-- **Nonsplit places.** Let `K` be a nonarchimedean local field over `F` in which `d` is not a
square, with the unitary splitting property. Let `τ₀` and `τ` be involutions of `B`, with `τ`
acting on `E` by conjugation, and `y` a `τ₀`-symmetric unit with `τ b * y = y * τ₀ b`. Suppose
`e₀` is an idempotent with `τ₀ e₀ = 1 - e₀` which some unit `j` conjugates to `1 - e₀`, and
that in every even-size matrix chart of `K(√d) ⊗_E B` adapted to `τ` the signed determinant of
the Gram matrix is a norm from `K(√d)`. Then `1 ⊗ y = x τ₀_K(x)` for a unit `x` of
`K ⊗[F] B`. -/
theorem exists_eq_mul_baseChange_nonsplit [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (hS : UnitaryInvolutionSplitting K)
    (τ₀ τ : FirstKindInvolution F B)
    (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))
    (y : Bˣ) (hy : τ₀ (y : B) = y) (hτy : ∀ b, τ b * y = y * τ₀ b)
    (e₀ : B) (he₀ : e₀ * e₀ = e₀) (hτe₀ : τ₀ e₀ = 1 - e₀) (j : Bˣ)
    (hj : (j : B) * e₀ = (1 - e₀) * j)
    (hnorm : ∀ (n : ℕ) (f : nonsplitAlg F E B K ≃ₐ[nonsplitField F E K]
        Matrix (Fin n) (Fin n) (nonsplitField F E K))
        (H : (Matrix (Fin n) (Fin n) (nonsplitField F E K))ˣ), Even n →
        Landherr.ct (nonsplitConjHom F E K) (H : Matrix (Fin n) (Fin n) _) = H →
        (∀ z, f (nonsplitInvolution F E B K τ z) =
          (↑H⁻¹ : Matrix (Fin n) (Fin n) _) * Landherr.ct (nonsplitConjHom F E K) (f z) *
            (H : Matrix (Fin n) (Fin n) _)) →
        ∃ b : nonsplitField F E K,
          star b * b = (-1) ^ (n / 2) * (H : Matrix (Fin n) (Fin n) _).det) :
    ∃ x : (K ⊗[F] B)ˣ, (1 : K) ⊗ₜ[F] (y : B) = x * τ₀.baseChange K x := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : Algebra.IsQuadraticExtension K (nonsplitField F E K) := nonsplit_isQuadratic F E K
  have : CharZero (nonsplitField F E K) :=
    charZero_of_injective_algebraMap (algebraMap K (nonsplitField F E K)).injective
  obtain ⟨f, H, hH, hf⟩ := exists_nonsplit_chart F E B K τ hτ hS
  revert f H
  generalize reducedDegree E B = n
  intro f H hH hf
  -- The ring isomorphism `K ⊗[F] B ≃ M_n(K(√d))` and its transport of `τ_K`.
  let Ψ : K ⊗[F] B ≃+* Matrix (Fin n) (Fin n) (nonsplitField F E K) :=
    (nonsplitEquiv F E B K).toRingEquiv.trans f.toRingEquiv
  have hΨτ : ∀ z, Ψ (τ.baseChange K z) = (↑H⁻¹ : Matrix (Fin n) (Fin n) _) *
      Landherr.ct (nonsplitConjHom F E K) (Ψ z) * (H : Matrix (Fin n) (Fin n) _) := by
    intro z
    change f (nonsplitEquiv F E B K (τ.baseChange K z)) = _
    rw [← nonsplitInvolution_equiv, hf]
    rfl
  let Φ : K ⊗[F] B ≃+* Module.End (nonsplitField F E K) (Fin n → nonsplitField F E K) :=
    Ψ.trans (Matrix.toLinAlgEquiv' :
      Matrix (Fin n) (Fin n) (nonsplitField F E K) ≃ₐ[_] _).toRingEquiv
  -- The idempotent `1 ⊗ e₀` and the unit `1 ⊗ j`.
  let incl : B →ₐ[F] K ⊗[F] B := Algebra.TensorProduct.includeRight
  let f₀ : K ⊗[F] B := (1 : K) ⊗ₜ[F] e₀
  let j₀ : (K ⊗[F] B)ˣ := Units.map incl.toMonoidHom j
  have hj₀v : (j₀ : K ⊗[F] B) = (1 : K) ⊗ₜ[F] (j : B) := rfl
  have hf₀ : f₀ * f₀ = f₀ := by
    change (1 : K) ⊗ₜ[F] e₀ * ((1 : K) ⊗ₜ[F] e₀) = (1 : K) ⊗ₜ[F] e₀
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, he₀]
  have hj₀ : (j₀ : K ⊗[F] B) * f₀ = (1 - f₀) * j₀ := by
    rw [hj₀v]
    change (1 : K) ⊗ₜ[F] (j : B) * ((1 : K) ⊗ₜ[F] e₀) =
      (1 - (1 : K) ⊗ₜ[F] e₀) * ((1 : K) ⊗ₜ[F] (j : B))
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hj, sub_mul, one_mul, sub_mul, one_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.tmul_sub]
  have hτf₀ : τ₀.baseChange K f₀ = 1 - f₀ := by
    change τ₀.baseChange K ((1 : K) ⊗ₜ[F] e₀) = 1 - (1 : K) ⊗ₜ[F] e₀
    rw [FirstKindInvolution.baseChange_tmul, hτe₀, TensorProduct.tmul_sub,
      Algebra.TensorProduct.one_def]
  -- `n` is even: `Φ (1 ⊗ e₀)` is conjugate to its complement.
  have hn : Even n := by
    have hp : IsIdempotentElem (Φ f₀) := by
      change Φ f₀ * Φ f₀ = Φ f₀
      rw [← map_mul, hf₀]
    have ha : ((Units.map Φ.toMonoidHom j₀ : (Module.End _ _)ˣ) : Module.End _ _) * Φ f₀ =
        (1 - Φ f₀) * ((Units.map Φ.toMonoidHom j₀ : (Module.End _ _)ˣ) : Module.End _ _) := by
      change Φ j₀ * Φ f₀ = (1 - Φ f₀) * Φ j₀
      rw [← map_mul, hj₀, map_mul, map_sub, map_one]
    have h1 := finrank_range_eq_finrank_ker hp _ ha
    have h2 := LinearMap.finrank_range_add_finrank_ker (Φ f₀)
    rw [Module.finrank_fin_fun] at h2
    exact ⟨Module.finrank (nonsplitField F E K) (LinearMap.range (Φ f₀)), by omega⟩
  -- The Gram matrix is congruent to the antidiagonal matrix.
  obtain ⟨b, hb⟩ := hnorm n f H hn hH hf
  have hct : ∀ X : Matrix (Fin n) (Fin n) (nonsplitField F E K),
      matrixTranspose (nonsplitConjInvolution F E K) n X =
        Landherr.ct (nonsplitConjHom F E K) X := fun X => Matrix.ext fun i j => rfl
  obtain ⟨P, hP⟩ := exists_even_gram_congruence (nonsplitConjInvolution F E K)
    (nonsplit_exists_conj_ne F E K) hn H (by rw [hct]; exact hH) (b := b) hb
  rw [hct] at hP
  obtain ⟨hX0, hX1, hX2⟩ := hyperbolic_conj_of_congruence (nonsplitConjHom F E K) hn P H hP
  -- Pull back the hyperbolic idempotent of the matrix algebra.
  set X : Matrix (Fin n) (Fin n) (nonsplitField F E K) :=
    (P : Matrix (Fin n) (Fin n) _) * halfIdempotent n * (↑P⁻¹ : Matrix (Fin n) (Fin n) _) with hXdef
  clear_value X
  let Ju : (Matrix (Fin n) (Fin n) (nonsplitField F E K))ˣ :=
    ⟨maxWittGram _ n, maxWittGram _ n, maxWittGram_sq n, maxWittGram_sq n⟩
  let Wu : (Matrix (Fin n) (Fin n) (nonsplitField F E K))ˣ := P * Ju * P⁻¹
  have hWu : (Wu : Matrix (Fin n) (Fin n) _) = (P : Matrix (Fin n) (Fin n) _) *
      maxWittGram (nonsplitField F E K) n * (↑P⁻¹ : Matrix (Fin n) (Fin n) _) := rfl
  let e' : K ⊗[F] B := Ψ.symm X
  have he' : e' * e' = e' := Ψ.injective (by rw [map_mul, Ψ.apply_symm_apply, hX0])
  have hτe' : τ.baseChange K e' = 1 - e' := Ψ.injective (by
    rw [hΨτ, Ψ.apply_symm_apply, hX1, map_sub, map_one, Ψ.apply_symm_apply])
  let W' : (K ⊗[F] B)ˣ := Units.map Ψ.symm.toMonoidHom Wu
  have hW' : (W' : K ⊗[F] B) * e' = (1 - e') * W' := Ψ.injective (by
    change Ψ (Ψ.symm Wu * Ψ.symm X) = Ψ ((1 - Ψ.symm X) * Ψ.symm Wu)
    rw [map_mul, map_mul, map_sub, map_one, Ψ.apply_symm_apply, Ψ.apply_symm_apply, hWu, hX2])
  obtain ⟨g, hg⟩ := exists_conj_of_conj_one_sub Φ hf₀ he' j₀ W' hj₀ hW'
  -- Conclude with the conjugated hyperbolic idempotent.
  let yK : (K ⊗[F] B)ˣ := Units.map incl.toMonoidHom y
  have hyK : (yK : K ⊗[F] B) = (1 : K) ⊗ₜ[F] (y : B) := rfl
  obtain ⟨z, hz⟩ := exists_eq_mul_involution_of_conj_idempotent (τ₀.baseChange K) yK
    (by rw [hyK, FirstKindInvolution.baseChange_tmul, hy]) f₀ hf₀ hτf₀ g e' hg
    (by rw [hyK, ← baseChange_mul_of_twist τ₀ τ (y : B) hτy K e', hτe'])
  exact ⟨z, hz⟩

end Nonsplit

end Langlands.CentralSimple
