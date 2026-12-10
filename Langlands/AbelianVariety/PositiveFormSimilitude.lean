import Langlands.MathlibBase

/-! # Similitudes of a positive definite rational form -/

noncomputable section

open Polynomial ComplexConjugate

namespace Langlands.AbelianVariety.PositiveFormSimilitude

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The matrix form of a similitude in a basis: `∑ₖ B(vₖ, vₗ)`-expansion of `B(T vᵢ, T vⱼ)`
for a basis orthogonal for `B`. -/
theorem sum_diag_mul_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℚ V) (v : Module.Basis ι ℚ V) (hv : B.IsOrthoᵢ v)
    (T : V →ₗ[ℚ] V) (q : ℚ) (hT : ∀ x y, B (T x) (T y) = q * B x y) (i j : ι) :
    ∑ k, B (v k) (v k) * LinearMap.toMatrix v v T k i * LinearMap.toMatrix v v T k j =
      q * B (v i) (v j) := by
  have hTv : ∀ i, T (v i) = ∑ k, LinearMap.toMatrix v v T k i • v k := fun i => by
    simp only [LinearMap.toMatrix_apply, v.sum_repr]
  have h := hT (v i) (v j)
  rw [hTv i, hTv j] at h
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · ring
  · intro l _ hlk
    simp [hv hlk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- **Eigenvalues of a similitude.** Let `B` be a symmetric positive definite rational
bilinear form on a finite-dimensional rational vector space and `T` a similitude of
multiplier `q`, `B (T x) (T y) = q B(x, y)`. Then every complex root `z` of the
characteristic polynomial of `T` satisfies `|z|² = q`. -/
theorem normSq_eq_of_isSimilitude [FiniteDimensional ℚ V] (T : V →ₗ[ℚ] V)
    (B : LinearMap.BilinForm ℚ V) (hB : B.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B x x) (q : ℚ)
    (hT : ∀ x y, B (T x) (T y) = q * B x y) (z : ℂ)
    (hz : aeval z (LinearMap.charpoly T) = 0) : Complex.normSq z = q := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    (LinearMap.BilinForm.isSymm_iff.mp hB)
  set M := LinearMap.toMatrix v v T with hM
  set d : Fin (Module.finrank ℚ V) → ℚ := fun k => B (v k) (v k) with hd
  have hdpos : ∀ k, 0 < d k := fun k => hpos _ (v.ne_zero k)
  have hrel : ∀ i j, ∑ k, d k * M k i * M k j = q * B (v i) (v j) :=
    sum_diag_mul_mul B v hv T q hT
  have hBv : ∀ i j, B (v i) (v j) = if i = j then d i else 0 := by
    intro i j
    split_ifs with hij
    · rw [hij]
    · exact hv hij
  -- a complex eigenvector of the matrix of `T`
  set Mc : Matrix (Fin (Module.finrank ℚ V)) (Fin (Module.finrank ℚ V)) ℂ := M.map (Rat.castHom ℂ) with hMc
  have hdet : (Matrix.scalar (Fin (Module.finrank ℚ V)) z - Mc).det = 0 := by
    rw [← Matrix.eval_charpoly, hMc, Matrix.charpoly_map, hM, LinearMap.charpoly_toMatrix,
      eval_map, ← hz, aeval_def]
    congr 1
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMw : ∀ k, ∑ i, (M k i : ℂ) * w i = z * w k := by
    intro k
    have h := congrFun hw k
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply,
      Matrix.mulVec_diagonal, sub_eq_zero] at h
    rw [h]
    simp [Matrix.mulVec, dotProduct, hMc]
  -- the Hermitian norm of `w` for the diagonal form
  set W : ℂ := ∑ k, (d k : ℂ) * (conj (w k) * w k) with hW
  have hWre : W = ((∑ k, d k * Complex.normSq (w k) : ℝ) : ℂ) := by
    rw [hW, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    norm_cast
  have hWpos : 0 < ∑ k, (d k : ℝ) * Complex.normSq (w k) := by
    obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
      by_contra h
      push Not at h
      exact hw0 (funext h)
    refine Finset.sum_pos' (fun i _ => mul_nonneg (by exact_mod_cast (hdpos i).le)
      (Complex.normSq_nonneg _)) ⟨k, Finset.mem_univ k, mul_pos (by exact_mod_cast hdpos k)
        (Complex.normSq_pos.mpr hk)⟩
  have hW0 : W ≠ 0 := by
    rw [hWre]
    exact_mod_cast hWpos.ne'
  -- compute `∑ₖ dₖ |(M w)ₖ|²` in two ways
  have h1 : ∑ k, (d k : ℂ) * (conj (∑ i, (M k i : ℂ) * w i) * ∑ j, (M k j : ℂ) * w j) =
      conj z * z * W := by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hMw k, map_mul]
    ring
  have h2 : ∑ k, (d k : ℂ) * (conj (∑ i, (M k i : ℂ) * w i) * ∑ j, (M k j : ℂ) * w j) =
      q * W := by
    have hexp : ∀ k, (d k : ℂ) * (conj (∑ i, (M k i : ℂ) * w i) * ∑ j, (M k j : ℂ) * w j) =
        ∑ i, ∑ j, ((d k * M k i * M k j : ℚ) : ℂ) * (conj (w i) * w j) := by
      intro k
      rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_ratCast]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun k _ => hexp k, Finset.sum_comm]
    simp_rw [Finset.sum_comm (γ := Fin (Module.finrank ℚ V)) (s := Finset.univ) (t := Finset.univ)
      (f := fun k j => ((d k * M k _ * M k j : ℚ) : ℂ) * (conj (w _) * w j))]
    simp_rw [← Finset.sum_mul, ← Rat.cast_sum, hrel, hBv]
    rw [hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      push_cast
      ring
    · intro j _ hji
      rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hji)]
      simp
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h3 : conj z * z = q := mul_right_cancel₀ hW0 (h1.symm.trans h2)
  rw [← Complex.normSq_eq_conj_mul_self] at h3
  exact_mod_cast h3

section Algebra

variable {E : Type*} [Ring E] [Algebra ℚ E] {F : Type*} [Field F] [Algebra ℚ F]

/-- **The rational polar form of a trace form.** If `t (σ a * a)` is rational for every `a`,
then `(x, y) ↦ t (σ x * y) + t (σ y * x)` is the image of a rational bilinear form. -/
theorem exists_bilinForm_of_trace (σ : E →ₗ[ℚ] E) (t : E →ₗ[ℚ] F)
    (hval : ∀ a, ∃ r : ℚ, algebraMap ℚ F r = t (σ a * a)) :
    ∃ B : LinearMap.BilinForm ℚ E,
      ∀ x y, algebraMap ℚ F (B x y) = t (σ x * y) + t (σ y * x) := by
  choose s hs using hval
  have hinj := (algebraMap ℚ F).injective
  have hb : ∀ x y, algebraMap ℚ F (s (x + y) - s x - s y) = t (σ x * y) + t (σ y * x) := by
    intro x y
    simp only [map_sub, hs, map_add, add_mul, mul_add]
    ring
  refine ⟨LinearMap.mk₂ ℚ (fun x y => s (x + y) - s x - s y) ?_ ?_ ?_ ?_, fun x y => hb x y⟩
  · intro x₁ x₂ y
    apply hinj
    rw [map_add, hb, hb, hb]
    simp only [map_add, add_mul, mul_add]
    ring
  · intro c x y
    apply hinj
    rw [smul_eq_mul, map_mul, hb, hb]
    simp only [map_smul, smul_mul_assoc, mul_smul_comm]
    simp only [Algebra.smul_def]
    ring
  · intro x y₁ y₂
    apply hinj
    rw [map_add, hb, hb, hb]
    simp only [map_add, add_mul, mul_add]
    ring
  · intro c x y
    apply hinj
    rw [smul_eq_mul, map_mul, hb, hb]
    simp only [map_smul, smul_mul_assoc, mul_smul_comm]
    simp only [Algebra.smul_def]
    ring

/-- **Weil's estimate from a positive involution.** Let `E` be a rational algebra with a
rational linear anti-multiplicative map `σ`, and `t` a rational linear functional with values
in a field of characteristic zero such that `t (σ a * a)` is a positive rational for every
`a ≠ 0`. If `π` is integral over `ℚ` and `σ π * π = q`, then every complex root `z` of the
minimal polynomial of `π` over `ℚ` satisfies `|z|² = q`. -/
theorem normSq_eq_of_involution_mul_self (σ : E →ₗ[ℚ] E)
    (hσ : ∀ x y, σ (x * y) = σ y * σ x) (t : E →ₗ[ℚ] F)
    (hpos : ∀ a, a ≠ 0 → ∃ r : ℚ, 0 < r ∧ algebraMap ℚ F r = t (σ a * a))
    {π : E} (hπ : IsIntegral ℚ π) {q : ℚ} (hq : σ π * π = algebraMap ℚ E q) {z : ℂ}
    (hz : aeval z (minpoly ℚ π) = 0) : Complex.normSq z = q := by
  have hinj := (algebraMap ℚ F).injective
  obtain ⟨BE, hBE⟩ := exists_bilinForm_of_trace σ t (fun a => by
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    · obtain ⟨r, -, hr⟩ := hpos a ha
      exact ⟨r, hr⟩)
  set V := Algebra.adjoin ℚ ({π} : Set E) with hV
  have : FiniteDimensional ℚ V := Algebra.finite_adjoin_simple_of_isIntegral hπ
  set πV : V := ⟨π, Algebra.subset_adjoin rfl⟩ with hπV
  set B : LinearMap.BilinForm ℚ V := BE.compl₁₂ V.val.toLinearMap V.val.toLinearMap with hB
  set T : V →ₗ[ℚ] V := Algebra.lmul ℚ V πV with hT
  have hBapp : ∀ x y : V, algebraMap ℚ F (B x y) = t (σ x * y) + t (σ y * x) :=
    fun x y => hBE x y
  have hTx : ∀ x : V, ((T x : V) : E) = π * x := fun x => rfl
  refine normSq_eq_of_isSimilitude T B ⟨fun x y => hinj ?_⟩ ?_ q ?_ z ?_
  · rw [hBapp, hBapp, add_comm]
  · intro x hx
    have hx' : (x : E) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨r, hr, hrt⟩ := hpos x hx'
    have hxx : B x x = 2 * r := hinj (by rw [hBapp, ← hrt, map_mul, map_ofNat, two_mul])
    rw [hxx]
    positivity
  · intro x y
    apply hinj
    rw [map_mul, hBapp, hBapp, hTx, hTx, hσ, hσ]
    have key : ∀ a b : E, t (σ a * σ π * (π * b)) = algebraMap ℚ F q * t (σ a * b) := by
      intro a b
      rw [show σ a * σ π * (π * b) = q • (σ a * b) by
        rw [mul_assoc, ← mul_assoc (σ π), hq, ← mul_assoc, ← Algebra.commutes, mul_assoc,
          ← Algebra.smul_def]]
      rw [map_smul, Algebra.smul_def]
    rw [key, key, mul_add]
  · obtain ⟨g, hg⟩ := LinearMap.minpoly_dvd_charpoly T
    have hmin : minpoly ℚ T = minpoly ℚ π := by
      rw [hT, minpoly.algHom_eq _ Algebra.lmul_injective,
        ← minpoly.algHom_eq V.val (fun a b h => Subtype.ext h) πV]
      rfl
    rw [hg, hmin, map_mul, hz, zero_mul]

/-- **The inverse of a similitude element.** If `π` is integral over `ℚ` and `σ π * π = q`
with `q ≠ 0`, then `π` is a unit and `σ π = q π⁻¹`. -/
theorem isUnit_and_eq_smul_inverse (σ : E → E) {π : E} (hπ : IsIntegral ℚ π) {q : ℚ}
    (hq0 : q ≠ 0) (hq : σ π * π = algebraMap ℚ E q) :
    IsUnit π ∧ σ π = q • Ring.inverse π := by
  set V := Algebra.adjoin ℚ ({π} : Set E) with hV
  have : FiniteDimensional ℚ V := Algebra.finite_adjoin_simple_of_isIntegral hπ
  set πV : V := ⟨π, Algebra.subset_adjoin rfl⟩ with hπV
  set u : E := q⁻¹ • σ π with hu_def
  have hu : u * π = 1 := by
    rw [hu_def, smul_mul_assoc, hq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hq0, map_one]
  have hinj : Function.Injective (Algebra.lmul ℚ V πV) := by
    intro x y hxy
    have hxy' : (π * x : E) = π * y := congrArg Subtype.val hxy
    apply Subtype.ext
    calc (x : E) = u * π * x := by rw [hu, one_mul]
      _ = u * π * y := by rw [mul_assoc, mul_assoc, hxy']
      _ = y := by rw [hu, one_mul]
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
  have hπw : π * (w : E) = 1 := congrArg Subtype.val hw
  have huw : u = w := by
    calc u = u * (π * w) := by rw [hπw, mul_one]
      _ = w := by rw [← mul_assoc, hu, one_mul]
  let U : Eˣ := ⟨π, u, by rw [huw, hπw], hu⟩
  have hinv : Ring.inverse π = u := Ring.inverse_unit U
  refine ⟨U.isUnit, ?_⟩
  rw [hinv, hu_def, smul_smul, mul_inv_cancel₀ hq0, one_smul]

end Algebra

end Langlands.AbelianVariety.PositiveFormSimilitude
