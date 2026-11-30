import Langlands.Algebra.CentralSimple.HyperbolicNonsplitLocal
import Langlands.Algebra.CentralSimple.MatrixInvolutionNormalForm
import Langlands.Algebra.CentralSimple.NumberFieldLandherr
import Langlands.Algebra.CentralSimple.LandherrNumberFieldNorm
import Langlands.Global.FiniteCompletionLocalField

/-! # Hyperbolic idempotents of algebras with unitary involution over number fields -/

noncomputable section

namespace Langlands.CentralSimple

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root Landherr
open NumberField
open scoped TensorProduct

universe u

section RevMatrix

variable {D : Type*} [Ring D] (r : ℕ)

/-- The antidiagonal permutation matrix of `M_r(D)`, with entries `1` at `(i, rev i)`. -/
def revMatrix : Matrix (Fin r) (Fin r) D := fun i j => if i.rev = j then 1 else 0

theorem revMatrix_mul_self : revMatrix r * revMatrix r = (1 : Matrix (Fin r) (Fin r) D) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, revMatrix]
  rw [Finset.sum_eq_single i.rev]
  · simp [Fin.rev_rev, Matrix.one_apply]
  · intro b _ hne
    simp [Ne.symm hne]
  · simp

/-- For even `r`, the antidiagonal matrix exchanges the two halves of the coordinates. -/
theorem revMatrix_mul_halfIdempotent (hr : Even r) :
    revMatrix r * halfIdempotent r = (halfComplement r * revMatrix r : Matrix (Fin r) (Fin r) D) := by
  obtain ⟨k, rfl⟩ := hr
  ext i j
  rw [halfIdempotent, halfComplement, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [revMatrix]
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

theorem transpose_map_revMatrix (θ : D → D) (h0 : θ 0 = 0) (h1 : θ 1 = 1) :
    ((revMatrix r : Matrix (Fin r) (Fin r) D).map θ).transpose = revMatrix r := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.map_apply, revMatrix]
  have h : (j.rev = i) ↔ (i.rev = j) := by
    constructor <;> rintro rfl <;> simp
  by_cases hij : i.rev = j
  · simp [hij, h.mpr hij, h1]
  · have hji : ¬ j.rev = i := fun h' => hij (h.mp h')
    simp [hij, hji, h0]

theorem transpose_map_halfIdempotent (θ : D → D) (h0 : θ 0 = 0) (h1 : θ 1 = 1) :
    ((halfIdempotent r : Matrix (Fin r) (Fin r) D).map θ).transpose = halfIdempotent r := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.map_apply, halfIdempotent, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    split_ifs <;> simp [h0, h1]
  · simp [hij, Ne.symm hij, h0]

end RevMatrix

section MatrixTwist

open Langlands.Algebra.CentralSimple in
/-- Let `τ` be an involution of the second kind of `M_r(D)`, `D` a central division algebra over
`L` and `r` even. Then some `τ`-symmetric unit `y` satisfies
`y⁻¹ τ(e₀) y = 1 - e₀` for the diagonal half idempotent `e₀`. -/
theorem exists_hyperbolic_twist_matrix {L D : Type*} [Field L] [DivisionRing D] [Algebra L D]
    [Algebra.IsCentral L D] {r : ℕ} [NeZero r] (hr : Even r) (σ : L →+* L)
    (hσ : ∃ ω, σ ω ≠ ω) (τ : Matrix (Fin r) (Fin r) D → Matrix (Fin r) (Fin r) D)
    (τ_add : ∀ X Y, τ (X + Y) = τ X + τ Y) (τ_mul : ∀ X Y, τ (X * Y) = τ Y * τ X)
    (τ_invol : ∀ X, τ (τ X) = X)
    (τ_alg : ∀ c, τ (algebraMap L (Matrix (Fin r) (Fin r) D) c) =
      algebraMap L (Matrix (Fin r) (Fin r) D) (σ c)) :
    ∃ y : (Matrix (Fin r) (Fin r) D)ˣ, τ (y : Matrix (Fin r) (Fin r) D) = y ∧
      (↑y⁻¹ : Matrix (Fin r) (Fin r) D) * τ (halfIdempotent r) * (y : Matrix (Fin r) (Fin r) D) =
        1 - halfIdempotent r := by
  have : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩⟩
  obtain ⟨θ, G, θ_add, θ_mul, -, θ_alg, hG, hτ⟩ :=
    exists_hermitian_normalForm σ hσ τ τ_add τ_mul τ_invol τ_alg
  have θ0 : θ 0 = 0 := by
    have h := θ_add 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have θ1 : θ 1 = 1 := by simpa using θ_alg 1
  let Ju : (Matrix (Fin r) (Fin r) D)ˣ :=
    ⟨revMatrix r, revMatrix r, revMatrix_mul_self r, revMatrix_mul_self r⟩
  have hJu : (Ju : Matrix (Fin r) (Fin r) D) = revMatrix r := rfl
  have hJi : ((Ju⁻¹ : (Matrix (Fin r) (Fin r) D)ˣ) : Matrix (Fin r) (Fin r) D) = revMatrix r := rfl
  refine ⟨G * Ju, ?_, ?_⟩
  · rw [hτ, Units.val_mul, transpose_map_mul θ θ_add θ_mul, hJu,
      transpose_map_revMatrix r θ θ0 θ1, hG]
    simp only [mul_assoc, Units.mul_inv, mul_one]
  · rw [hτ, transpose_map_halfIdempotent r θ θ0 θ1, mul_inv_rev, Units.val_mul, Units.val_mul,
      hJi, hJu]
    have key : revMatrix r * halfIdempotent r * revMatrix r =
        (1 - halfIdempotent r : Matrix (Fin r) (Fin r) D) := by
      rw [revMatrix_mul_halfIdempotent r hr, mul_assoc, revMatrix_mul_self, mul_one,
        one_sub_halfIdempotent]
    rw [← key]
    simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- Let `B ≃ M_r(D)` with `D` a central division algebra over `F` and `r` even, and let `τ`
be an involution of the second kind of `B`. Then there are a `τ`-symmetric unit `y`, an
idempotent `e₀` with `y⁻¹ τ(e₀) y = 1 - e₀`, and a unit `j` with `j e₀ = (1 - e₀) j`. -/
theorem exists_hyperbolic_twist {F B D : Type*} [Field F] [Ring B] [Algebra F B]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] {r : ℕ} [NeZero r] (hr : Even r)
    (Φ : B ≃ₐ[F] Matrix (Fin r) (Fin r) D) (σ : F →+* F) (hσ : ∃ ω, σ ω ≠ ω) (τ : B → B)
    (τ_add : ∀ x y, τ (x + y) = τ x + τ y) (τ_mul : ∀ x y, τ (x * y) = τ y * τ x)
    (τ_invol : ∀ x, τ (τ x) = x) (τ_alg : ∀ c, τ (algebraMap F B c) = algebraMap F B (σ c)) :
    ∃ (y : Bˣ) (e₀ : B) (j : Bˣ), τ (y : B) = y ∧ e₀ * e₀ = e₀ ∧
      (↑y⁻¹ : B) * τ e₀ * y = 1 - e₀ ∧ (j : B) * e₀ = (1 - e₀) * j := by
  let τ' : Matrix (Fin r) (Fin r) D → Matrix (Fin r) (Fin r) D := fun X => Φ (τ (Φ.symm X))
  have hτ' : ∀ X, τ' X = Φ (τ (Φ.symm X)) := fun X => rfl
  obtain ⟨y', hy', hye'⟩ := exists_hyperbolic_twist_matrix hr σ hσ τ'
    (fun X Y => by rw [hτ', hτ', hτ', map_add, τ_add, map_add])
    (fun X Y => by rw [hτ', hτ', hτ', map_mul, τ_mul, map_mul])
    (fun X => by rw [hτ', hτ', AlgEquiv.symm_apply_apply, τ_invol, AlgEquiv.apply_symm_apply])
    (fun c => by rw [hτ', AlgEquiv.commutes, τ_alg, AlgEquiv.commutes])
  let Ju : (Matrix (Fin r) (Fin r) D)ˣ :=
    ⟨revMatrix r, revMatrix r, revMatrix_mul_self r, revMatrix_mul_self r⟩
  let ψ : Matrix (Fin r) (Fin r) D →* B := Φ.symm.toAlgHom.toRingHom.toMonoidHom
  have hψ : ∀ X, ψ X = Φ.symm X := fun X => rfl
  refine ⟨Units.map ψ y', Φ.symm (halfIdempotent r), Units.map ψ Ju, ?_, ?_, ?_, ?_⟩
  · change τ (Φ.symm y') = Φ.symm y'
    calc τ (Φ.symm y') = Φ.symm (Φ (τ (Φ.symm y'))) := (Φ.symm_apply_apply _).symm
      _ = Φ.symm y' := by rw [← hτ', hy']
  · rw [← map_mul, halfIdempotent_mul_self]
  · change Φ.symm (↑y'⁻¹ : Matrix (Fin r) (Fin r) D) * τ (Φ.symm (halfIdempotent r)) *
      Φ.symm y' = 1 - Φ.symm (halfIdempotent r)
    apply Φ.injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, ← hτ', hye',
      map_sub, map_one, AlgEquiv.apply_symm_apply]
  · change Φ.symm (revMatrix r) * Φ.symm (halfIdempotent r) =
      (1 - Φ.symm (halfIdempotent r)) * Φ.symm (revMatrix r)
    rw [← map_mul, revMatrix_mul_halfIdempotent r hr, ← one_sub_halfIdempotent, map_mul,
      map_sub, map_one]

end MatrixTwist

section TwistInvolution

variable {K B : Type*} [CommRing K] [Ring B] [Algebra K B] (τ : FirstKindInvolution K B)
  (y : Bˣ) (hy : τ (y : B) = y)

include hy in
theorem involution_inv_mul_eq_one : τ (↑y⁻¹ : B) * y = 1 := by
  conv_lhs => rw [← hy]
  rw [← FirstKindInvolution.map_mul, Units.mul_inv, FirstKindInvolution.map_one]

/-- The involution `b ↦ y⁻¹ τ(b) y` defined by a `τ`-symmetric unit `y`. -/
def twistInvolution : FirstKindInvolution K B where
  toLinearMap :=
    { toFun := fun b => (↑y⁻¹ : B) * τ b * y
      map_add' := fun a b => by
        rw [FirstKindInvolution.map_add, mul_add, add_mul]
      map_smul' := fun c b => by
        rw [RingHom.id_apply, FirstKindInvolution.map_smul, mul_smul_comm, smul_mul_assoc] }
  map_one' := by
    change (↑y⁻¹ : B) * τ 1 * y = 1
    rw [FirstKindInvolution.map_one, mul_one, Units.inv_mul]
  map_mul' := fun a b => by
    change (↑y⁻¹ : B) * τ (a * b) * y = (↑y⁻¹ : B) * τ b * y * ((↑y⁻¹ : B) * τ a * y)
    rw [FirstKindInvolution.map_mul]
    calc (↑y⁻¹ : B) * (τ b * τ a) * y = (↑y⁻¹ : B) * τ b * 1 * τ a * y := by
          simp only [mul_one, mul_assoc]
      _ = _ := by rw [← Units.mul_inv y]; simp only [mul_assoc]
  involutive' := fun b => by
    change (↑y⁻¹ : B) * τ ((↑y⁻¹ : B) * τ b * y) * y = b
    rw [FirstKindInvolution.map_mul, FirstKindInvolution.map_mul,
      FirstKindInvolution.apply_apply, hy]
    calc (↑y⁻¹ : B) * ((y : B) * (b * τ (↑y⁻¹ : B))) * y =
        ((↑y⁻¹ : B) * y) * b * (τ (↑y⁻¹ : B) * y) := by simp only [mul_assoc]
      _ = b := by rw [Units.inv_mul, involution_inv_mul_eq_one τ y hy, one_mul, mul_one]

theorem twistInvolution_apply (b : B) : twistInvolution τ y hy b = (↑y⁻¹ : B) * τ b * y := rfl

theorem twistInvolution_unit : twistInvolution τ y hy (y : B) = y := by
  rw [twistInvolution_apply, hy, Units.inv_mul, one_mul]

theorem mul_twistInvolution (b : B) : τ b * y = y * twistInvolution τ y hy b := by
  rw [twistInvolution_apply, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

theorem twistInvolution_algebraMap {E : Type*} [CommRing E] [Algebra E B] (c : E → E)
    (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (c e)) (e : E) :
    twistInvolution τ y hy (algebraMap E B e) = algebraMap E B (c e) := by
  rw [twistInvolution_apply, hτ, ← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]

end TwistInvolution

section NumberField

variable (F E : Type u) [Field F] [NumberField F] [IsTotallyComplex F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  (B : Type u) [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]

attribute [local instance] nonsplitAlgebra nonsplit_isScalarTower nonsplit_smulCommClass

/-- **Hyperbolic idempotents from Landherr's theorem.** Let `E/F` be a separable quadratic
extension of a totally complex number field, `B` central simple over `E` and `τ` an involution
of `B` acting on `E` by the conjugation. Let `y` be a `τ`-symmetric unit, `e₀` an idempotent with
`y⁻¹ τ(e₀) y = 1 - e₀` and `j` a unit with `j e₀ = (1 - e₀) j`. Suppose that at every finite
place where `d = skewSq F E` is not a square, the signed Gram determinant of every even-size
matrix chart of `K_v(√d) ⊗_E B` adapted to `τ` is a norm. Then `B` has an idempotent `e` with
`τ e = 1 - e` and a unit `P` with `P e = (1 - e) P`. -/
theorem exists_hyperbolic_idempotent (τ : FirstKindInvolution F B)
    (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))
    (y : Bˣ) (hy : τ (y : B) = y) (e₀ : B) (he₀ : e₀ * e₀ = e₀)
    (hye₀ : (↑y⁻¹ : B) * τ e₀ * y = 1 - e₀) (j : Bˣ) (hj : (j : B) * e₀ = (1 - e₀) * j)
    (hnorm : ∀ (v : Global.FinitePlace F)
        [Fact (¬ IsSquare (algebraMap F (v.adicCompletion F) (skewSq F E)))] (n : ℕ)
        (f : nonsplitAlg F E B (v.adicCompletion F) ≃ₐ[nonsplitField F E (v.adicCompletion F)]
          Matrix (Fin n) (Fin n) (nonsplitField F E (v.adicCompletion F)))
        (H : (Matrix (Fin n) (Fin n) (nonsplitField F E (v.adicCompletion F)))ˣ), Even n →
        Landherr.ct (nonsplitConjHom F E (v.adicCompletion F)) (H : Matrix (Fin n) (Fin n) _) =
          H →
        (∀ z, f (nonsplitInvolution F E B (v.adicCompletion F) τ z) =
          (↑H⁻¹ : Matrix (Fin n) (Fin n) _) *
            Landherr.ct (nonsplitConjHom F E (v.adicCompletion F)) (f z) *
            (H : Matrix (Fin n) (Fin n) _)) →
        ∃ b : nonsplitField F E (v.adicCompletion F),
          star b * b = (-1) ^ (n / 2) * (H : Matrix (Fin n) (Fin n) _).det) :
    ∃ (e : B) (P : Bˣ), e * e = e ∧ τ e = 1 - e ∧ (P : B) * e = (1 - e) * P := by
  classical
  let τ₀ := twistInvolution τ y hy
  have hτ₀ : ∀ e : E, τ₀ (algebraMap E B e) = algebraMap E B (conjugation F E e) :=
    twistInvolution_algebraMap τ y hy _ hτ
  have hτ₀y : τ₀ (y : B) = y := twistInvolution_unit τ y hy
  have hτy : ∀ b, τ b * y = y * τ₀ b := mul_twistInvolution τ y hy
  have hτ₀e₀ : τ₀ e₀ = 1 - e₀ := hye₀
  have hloc : ∀ v : Global.Place F, ∃ x : (Global.placeCompletion F v ⊗[F] B)ˣ,
      (1 : Global.placeCompletion F v) ⊗ₜ[F] (y : B) =
        (x : Global.placeCompletion F v ⊗[F] B) * τ₀.baseChange (Global.placeCompletion F v) x := by
    intro v
    rcases v with w | v
    · exact exists_eq_mul_baseChange_infinitePlace F E τ₀ hτ₀ w y hτ₀y
    · by_cases hsq : IsSquare (algebraMap F (v.adicCompletion F) (skewSq F E))
      · exact exists_eq_mul_baseChange_of_isSquare F E τ₀ hτ₀ (v.adicCompletion F) hsq y hτ₀y
      · let _ := Global.FiniteCompletion.valuativeRel v
        have _ := Global.FiniteCompletion.isNonarchimedeanLocalField v
        have : Fact (¬ IsSquare (algebraMap F (v.adicCompletion F) (skewSq F E))) := ⟨hsq⟩
        exact exists_eq_mul_baseChange_nonsplit F E B (v.adicCompletion F)
          (finiteCompletion_unitaryInvolutionSplitting v) τ₀ τ hτ y hτ₀y hτy e₀ he₀ hτ₀e₀ j hj
          (hnorm v)
  obtain ⟨x, hx⟩ := numberFieldLandherr F E B τ₀ hτ₀ y hτ₀y hloc
  -- Notation for `x`, `x⁻¹` and their images under `τ₀`.
  set X : B := (x : B) with hX
  set Xi : B := (↑x⁻¹ : B) with hXi
  have hXXi : X * Xi = 1 := Units.mul_inv x
  have hXiX : Xi * X = 1 := Units.inv_mul x
  have hTTi : τ₀ X * τ₀ Xi = 1 := by
    rw [← FirstKindInvolution.map_mul, hXiX, FirstKindInvolution.map_one]
  have hyinv : (↑y⁻¹ : B) = τ₀ Xi * Xi := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hx]
    calc X * τ₀ X * (τ₀ Xi * Xi) = X * (τ₀ X * τ₀ Xi) * Xi := by simp only [mul_assoc]
      _ = 1 := by rw [hTTi, mul_one, hXXi]
  have hτb : ∀ b, τ b = y * τ₀ b * (↑y⁻¹ : B) := by
    intro b
    rw [← hτy, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨X * e₀ * Xi, x * j * x⁻¹, ?_, ?_, ?_⟩
  · calc X * e₀ * Xi * (X * e₀ * Xi) = X * e₀ * (Xi * X) * e₀ * Xi := by simp only [mul_assoc]
      _ = X * e₀ * Xi := by rw [hXiX, mul_one, mul_assoc X e₀ e₀, he₀]
  · rw [hτb, hyinv, hx, FirstKindInvolution.map_mul, FirstKindInvolution.map_mul, hτ₀e₀]
    have hTiT : τ₀ Xi * τ₀ X = 1 := by
      rw [← FirstKindInvolution.map_mul, hXXi, FirstKindInvolution.map_one]
    calc X * τ₀ X * (τ₀ Xi * ((1 - e₀) * τ₀ X)) * (τ₀ Xi * Xi) =
        X * (τ₀ X * τ₀ Xi) * (1 - e₀) * (τ₀ X * τ₀ Xi) * Xi := by simp only [mul_assoc]
      _ = 1 - X * e₀ * Xi := by
          rw [hTTi, mul_one, mul_one, mul_sub, sub_mul, mul_one, hXXi]
  · rw [Units.val_mul, Units.val_mul]
    change X * j * Xi * (X * e₀ * Xi) = (1 - X * e₀ * Xi) * (X * j * Xi)
    calc X * j * Xi * (X * e₀ * Xi) = X * ((j : B) * e₀) * Xi := by
          rw [show X * j * Xi * (X * e₀ * Xi) = X * j * (Xi * X) * e₀ * Xi by
            simp only [mul_assoc], hXiX, mul_one, mul_assoc X]
      _ = X * j * Xi - X * e₀ * j * Xi := by
          rw [hj, sub_mul, one_mul, mul_sub, sub_mul, mul_assoc X e₀]
      _ = (1 - X * e₀ * Xi) * (X * j * Xi) := by
          rw [sub_mul, one_mul]
          congr 1
          calc X * e₀ * j * Xi = X * e₀ * (Xi * X) * j * Xi := by rw [hXiX, mul_one]
            _ = X * e₀ * Xi * (X * j * Xi) := by simp only [mul_assoc]

end NumberField

end Langlands.CentralSimple
