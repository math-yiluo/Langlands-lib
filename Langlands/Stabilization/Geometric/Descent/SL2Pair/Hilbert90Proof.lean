import Langlands.Stabilization.Geometric.Descent.SL2Pair.Frame
import Langlands.LinearAlgebra.GaloisVectorDescentInfinite

/-! # Hilbert 90 for geometric points of `SL₂`: proof -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped MatrixGroups CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

/-- A matrix trivializing a family of determinant-one matrices can be normalized to
determinant one: if `M i * f_i(P) = P` with `P` invertible and `det M i = 1`, then the
same holds for some `Q` of determinant one. -/
theorem exists_sl_mul_map_eq {K : Type*} [Field K] {I : Type*} (f : I → K →+* K)
    (M : I → SL(2, K)) (P : GL (Fin 2) K)
    (hP : ∀ i, (M i : Matrix (Fin 2) (Fin 2) K) * (P : Matrix (Fin 2) (Fin 2) K).map (f i) =
      P) :
    ∃ Q : SL(2, K), ∀ i, M i * Matrix.SpecialLinearGroup.map (f i) Q = Q := by
  set d := (P : Matrix (Fin 2) (Fin 2) K).det
  have hd : d ≠ 0 := (Matrix.GeneralLinearGroup.det P).ne_zero
  have hfd (i : I) : f i d = d := by
    have h := congrArg Matrix.det (hP i)
    rwa [Matrix.det_mul, (M i).prop, one_mul, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det] at h
  let D : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![d⁻¹, 1]
  have hQ : ((P : Matrix (Fin 2) (Fin 2) K) * D).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    exact mul_inv_cancel₀ hd
  have hD (i : I) : D.map (f i) = D := by
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext m
    fin_cases m
    · simp [map_inv₀, hfd]
    · simp
  refine ⟨⟨(P : Matrix (Fin 2) (Fin 2) K) * D, hQ⟩, fun i => ?_⟩
  apply Subtype.ext
  change (M i : Matrix (Fin 2) (Fin 2) K) * ((P : Matrix (Fin 2) (Fin 2) K) * D).map (f i) =
    (P : Matrix (Fin 2) (Fin 2) K) * D
  rw [Matrix.map_mul, hD, ← Matrix.mul_assoc, hP i]

/-- Every locally constant crossed homomorphism from the absolute Galois group of a
characteristic-zero field into the geometric points of `SL₂` has the form
`σ ↦ g⁻¹ σ(g)`. -/
theorem hilbert90 : Hilbert90Statement.{u} := by
  intro k _ _ c hc hmul
  let K := AlgebraicClosure k
  let e := SpecialLinear.affinePointsEquiv (Fin 2) (CommRingCat.of k) (CommAlgCat.of k K)
  have he (σ : K ≃ₐ[k] K) (x : barSpec k ⟶ (factor k).X) :
      e (galArrow σ ≫ x) = Matrix.SpecialLinearGroup.map (σ : K →+* K) (e x) :=
    Corepresented.affinePointsEquiv_naturality _ _ _ x
  have hone : galArrow (1 : Field.absoluteGaloisGroup k) = 𝟙 _ := GaloisCocycle.arrow_one k K
  have hc1 : c 1 = 1 := by
    have h := hmul 1 1
    rw [hone, Category.id_comp, mul_one] at h
    exact (mul_left_cancel (h.symm.trans (mul_one _).symm))
  have hcoc (σ τ : K ≃ₐ[k] K) :
      e (c (σ * τ)) = e (c σ) * Matrix.SpecialLinearGroup.map (σ : K →+* K) (e (c τ)) := by
    rw [← he]
    exact (congrArg e (hmul σ τ)).trans (map_mul e _ _)
  let M : Gal(K/k) → Matrix (Fin 2) (Fin 2) K := fun σ => (e (c σ) : Matrix (Fin 2) (Fin 2) K)
  have hMlc : IsLocallyConstant M :=
    hc.comp fun x => ((e x : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)
  have hM1 : M 1 = 1 := by
    change ((e (c 1) : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) = 1
    rw [hc1, map_one]
    rfl
  have hM (σ τ : Gal(K/k)) : M (σ * τ) = M σ * (M τ).map σ := by
    change ((e (c (σ * τ)) : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) = _
    rw [hcoc]
    rfl
  obtain ⟨P, hP⟩ :=
    Langlands.LinearAlgebra.GaloisVectorDescent.exists_matrix_coboundary_of_isLocallyConstant
      M hMlc hM1 hM
  obtain ⟨Q, hQ⟩ := exists_sl_mul_map_eq (fun σ : Gal(K/k) => (σ : K →+* K))
    (fun σ => (e (c σ) : SL(2, K))) P hP
  refine ⟨e.symm Q⁻¹, fun σ => e.injective ?_⟩
  have h1 := he σ (e.symm Q⁻¹)
  rw [MulEquiv.apply_symm_apply] at h1
  rw [map_mul, MulEquiv.apply_symm_apply]
  refine Eq.trans ?_ h1.symm
  rw [map_inv, inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]
  exact hQ σ

end Langlands.Stabilization.Geometric.Descent.SL2Pair
