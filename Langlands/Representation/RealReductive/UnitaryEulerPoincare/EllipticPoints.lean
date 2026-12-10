import Langlands.Shimura.Unitary.HarrisClozelRegularTwistedOrbitClosed
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs
import Langlands.Shimura.Unitary.Signature

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.UnitaryEulerPoincare

open Matrix _root_.Polynomial Langlands.Shimura Langlands.Shimura.ClozelRealPlace

variable {n : ℕ}

/-- Conjugate points of `GL_n(ℂ)` have the same characteristic polynomial. -/
theorem charpoly_eq_of_isConj {g g' : ComplexGroup n} (h : IsConj g g') :
    (matrixOf g').charpoly = (matrixOf g).charpoly := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  simpa using charpoly_matrixOf_conj c⁻¹ g

/-- Regularity and ellipticity are invariant under conjugation in `GL_n(ℂ)`. -/
theorem isRegular_iff_and_isElliptic_iff_of_isConj {g g' : ComplexGroup n} (h : IsConj g g') :
    (ClozelRealPlace.IsRegular g ↔ ClozelRealPlace.IsRegular g') ∧
      (ClozelRealPlace.IsElliptic g ↔ ClozelRealPlace.IsElliptic g') := by
  unfold ClozelRealPlace.IsRegular ClozelRealPlace.IsElliptic
  rw [charpoly_eq_of_isConj h]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Over `ℂ`, the roots of a characteristic polynomial can be listed by `Fin n`. -/
theorem exists_map_univ_eq_roots (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ d : Fin n → ℂ, Finset.univ.val.map d = A.charpoly.roots := by
  set l := A.charpoly.roots.toList with hl_def
  have hl : l.length = n := by
    rw [hl_def, Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  refine ⟨fun k => l.get (Fin.cast hl.symm k), ?_⟩
  rw [Fin.univ_val_map]
  have hof : List.ofFn (fun k : Fin n => l.get (Fin.cast hl.symm k)) = l := by
    apply List.ext_get
    · rw [List.length_ofFn, hl]
    · intro i h1 h2
      simp
  rw [hof, hl_def, Multiset.coe_toList]

/-- The characteristic polynomial of a diagonal matrix listing the roots of `A` is that of
`A`. -/
theorem charpoly_diagonal_eq_of_map_eq_roots (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (hd : Finset.univ.val.map d = A.charpoly.roots) :
    (diagonal d).charpoly = A.charpoly := by
  rw [Matrix.charpoly_diagonal, ← Finset.prod_map_val]
  have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic A)
    (by rw [IsAlgClosed.card_roots_eq_natDegree])
  rw [← hd, Multiset.map_map] at h
  exact h

/-- The diagonal point of `GL_n(ℂ)` with entries of absolute value `1`. -/
def unitDiagonal (d : Fin n → ℂ) (hd : ∀ k, ‖d k‖ = 1) : ComplexGroup n where
  val := fun _ => diagonal d
  inv := fun _ => diagonal (star d)
  val_inv := by
    funext u
    change diagonal d * diagonal (star d) = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    rw [Pi.star_apply]
    change d k * (starRingEnd ℂ) (d k) = _
    rw [Complex.mul_conj', hd k]
    simp
  inv_val := by
    funext u
    change diagonal (star d) * diagonal d = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    rw [Pi.star_apply, mul_comm]
    change d k * (starRingEnd ℂ) (d k) = _
    rw [Complex.mul_conj', hd k]
    simp

@[simp] theorem matrixOf_unitDiagonal (d : Fin n → ℂ) (hd : ∀ k, ‖d k‖ = 1) :
    matrixOf (unitDiagonal d hd) = diagonal d := rfl

/-- A diagonal point with entries of absolute value `1` lies in `U(p, q)`. -/
theorem unitDiagonal_mem_unitary {p : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (hσ : ∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)
    (d : Fin n → ℂ) (hd : ∀ k, ‖d k‖ = 1) : unitDiagonal d hd ∈ σ.unitary := by
  rw [AlgebraInvolution.mem_unitary_iff]
  funext u
  change diagonal d * σ (fun _ => diagonal d) u = 1
  rw [show u = () from rfl, hσ, star_eq_conjTranspose, diagonal_conjTranspose, signatureMatrix,
    diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  have h1 : d k * star (d k) = 1 := by
    change d k * (starRingEnd ℂ) (d k) = 1
    rw [Complex.mul_conj', hd k]
    simp
  rw [Pi.star_apply]
  split_ifs
  · rw [one_mul, mul_one, h1]
  · rw [neg_one_mul, mul_neg_one, neg_neg, h1]

/-- A regular elliptic point of `GL_n(ℂ)` is conjugate to a diagonal point with entries of
absolute value `1`. -/
theorem exists_isConj_unitDiagonal {g : ComplexGroup n} (hr : ClozelRealPlace.IsRegular g)
    (he : ClozelRealPlace.IsElliptic g) :
    ∃ (d : Fin n → ℂ) (hd : ∀ k, ‖d k‖ = 1), IsConj g (unitDiagonal d hd) := by
  obtain ⟨d, hdroots⟩ := exists_map_univ_eq_roots (matrixOf g)
  have hd : ∀ k, ‖d k‖ = 1 := fun k =>
    he _ (hdroots ▸ Multiset.mem_map_of_mem d (Finset.mem_univ_val k))
  refine ⟨d, hd, ?_⟩
  obtain ⟨y, hy⟩ := exists_conj_eq_of_charpoly_eq hr (b := unitDiagonal d hd)
    (by rw [matrixOf_unitDiagonal]; exact charpoly_diagonal_eq_of_map_eq_roots _ d hdroots)
  exact isConj_iff.mpr ⟨y⁻¹, by rw [inv_inv]; exact hy⟩

/-- A regular elliptic point of `GL_n(ℂ)` is conjugate to a point of `U(p, q)`. -/
theorem exists_isConj_unitary {p : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (hσ : ∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)
    {g : ComplexGroup n} (hr : ClozelRealPlace.IsRegular g) (he : ClozelRealPlace.IsElliptic g) :
    ∃ t : σ.unitary, IsConj g (t : ComplexGroup n) := by
  obtain ⟨d, hd, hg⟩ := exists_isConj_unitDiagonal hr he
  exact ⟨⟨_, unitDiagonal_mem_unitary σ hσ d hd⟩, hg⟩

/-- On a point of the unitary group, the twisted norm is the square. -/
theorem twistedNorm_of_mem_unitary (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    {t : ComplexGroup n} (ht : t ∈ σ.unitary) : σ.twistedNorm t = t * t := by
  have h : t = σ.inverseUnits t := ht
  rw [AlgebraInvolution.twistedNorm, ← h]

/-- A regular elliptic point of `GL_n(ℂ)` is conjugate to a twisted norm. -/
theorem exists_isConj_twistedNorm {p : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (hσ : ∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p)
    {g : ComplexGroup n} (hr : ClozelRealPlace.IsRegular g) (he : ClozelRealPlace.IsElliptic g) :
    ∃ δ : ComplexGroup n, IsConj (σ.twistedNorm δ) g := by
  obtain ⟨d, hd, hg⟩ := exists_isConj_unitDiagonal hr he
  let e : Fin n → ℂ := fun k => Complex.exp ((Complex.arg (d k) / 2 : ℝ) * Complex.I)
  have he1 : ∀ k, ‖e k‖ = 1 := fun k => Complex.norm_exp_ofReal_mul_I _
  have hee : unitDiagonal e he1 * unitDiagonal e he1 = unitDiagonal d hd := by
    apply Units.ext
    funext u
    change diagonal e * diagonal e = diagonal d
    rw [diagonal_mul_diagonal]
    congr 1
    funext k
    simp only [e, ← Complex.exp_add]
    have h := Complex.norm_mul_exp_arg_mul_I (d k)
    rw [hd k, Complex.ofReal_one, one_mul] at h
    refine Eq.trans ?_ h
    congr 1
    push_cast
    ring
  refine ⟨unitDiagonal e he1, ?_⟩
  rw [twistedNorm_of_mem_unitary σ (unitDiagonal_mem_unitary σ hσ e he1), hee]
  exact hg.symm

end Langlands.RealReductive.UnitaryEulerPoincare
