import Langlands.Algebra.CentralSimple.UnitaryRegularNonsplit

/-! # Diagonal Hermitian coordinates for a regular power -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open Langlands.CentralSimple.UnitaryPoints
open Langlands.Shimura Langlands.Shimura.FiniteUnitary

namespace Langlands.BaseChange.Unitary

variable {F C : Type*} [Field F] [CharZero F] [Field C] [Algebra F C]
  (c : AlgebraInvolution F C)

/-- Over a characteristic-zero field with a nontrivial coefficient involution,
there are norm-one entries whose prescribed positive powers are pairwise distinct. -/
theorem exists_normOne_with_injective_pow (hc : ∃ t, c t ≠ t) (n l : ℕ) (hl : 0 < l) :
    ∃ d : Fin n → C, (∀ i, d i * c (d i) = 1) ∧ Function.Injective (fun i => d i ^ l) := by
  obtain ⟨t, ht⟩ := hc
  let r := involutionRingHom c
  let b (m : F) := (t + algebraMap F C m) / (c t + algebraMap F C m)
  have hnum (m : F) : t + algebraMap F C m ≠ 0 := by
    intro h
    have he := congrArg r h
    change r (t + algebraMap F C m) = r 0 at he
    rw [map_add, map_zero] at he
    change c t + c (algebraMap F C m) = 0 at he
    rw [c.apply_algebraMap] at he
    exact ht (add_right_cancel (he.trans h.symm))
  have hden (m : F) : c t + algebraMap F C m ≠ 0 := by
    intro h
    apply hnum m
    have he := congrArg r h
    change r (c t + algebraMap F C m) = r 0 at he
    rw [map_add, map_zero] at he
    change c (c t) + c (algebraMap F C m) = 0 at he
    simpa only [c.apply_apply, c.apply_algebraMap] using he
  have hnorm (m : F) : b m * c (b m) = 1 := by
    change b m * r (b m) = 1
    have h₁ : r t = c t := rfl
    have h₂ : r (c t) = t := c.apply_apply _
    have h₃ : r (algebraMap F C m) = algebraMap F C m := c.apply_algebraMap _
    simp only [b, map_div₀, map_add, h₁, h₂, h₃]
    rw [div_mul_div_comm, mul_comm (c t + algebraMap F C m),
      div_self (mul_ne_zero (hnum m) (hden m))]
  have hb : Function.Injective b := by
    intro m m' h
    simp only [b] at h
    rw [div_eq_div_iff (hden m) (hden m')] at h
    have he : (algebraMap F C m - algebraMap F C m') * (c t - t) = 0 := by
      linear_combination h
    exact (algebraMap F C).injective (sub_eq_zero.mp
      ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr ht)))
  have hfinite (x : C) : Set.Finite {y : C | y ^ l = x} := by
    let p : Polynomial C := Polynomial.X ^ l - Polynomial.C x
    have hp : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hl _
    apply (Polynomial.finite_setOfPred_isRoot hp).subset
    intro y hy
    simpa [p, Polynomial.IsRoot, sub_eq_zero] using hy
  have hInf : (Set.range (fun m => b m ^ l)).Infinite := by
    intro h
    have hB := h.biUnion (t := fun x => {y : C | y ^ l = x}) (fun x _ => hfinite x)
    exact (Set.infinite_range_of_injective hb) (hB.subset fun y ⟨m, hm⟩ =>
      Set.mem_iUnion₂.mpr ⟨b m ^ l, ⟨m, rfl⟩, by rw [← hm]; rfl⟩)
  have : Infinite (Set.range (fun m => b m ^ l)) := Set.infinite_coe_iff.mpr hInf
  let e : Fin n ↪ Set.range (fun m => b m ^ l) :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  choose m hm using fun i => (e i).property
  refine ⟨fun i => b (m i), fun i => hnorm (m i), fun i j h => e.injective (Subtype.ext ?_)⟩
  exact (hm i).symm.trans (h.trans (hm j))

variable {n : ℕ}
local notation "A" => Matrix (Fin n) (Fin n) C

/-- Diagonal algebra in the coordinates given by a change of basis. -/
def conjugatedDiagonal (Q : Aˣ) : (Fin n → C) →ₐ[C] A :=
  (conjAlgHom Q).comp (Matrix.diagonalAlgHom C)

/-- A Hermitian adjoint has diagonal coordinates in which its action on the
whole diagonal algebra is entrywise coefficient conjugation. -/
theorem exists_diagonal_involutionChart (hn : 0 < n) (hc : ∃ t, c t ≠ t)
    (ρ : AlgebraInvolution F A) (hρ : ∀ a : C, ρ (algebraMap C A a) = algebraMap C A (c a)) :
    ∃ Q : Aˣ, ∀ d : Fin n → C,
      ρ (conjAlgHom Q (Matrix.diagonal d)) = conjAlgHom Q (Matrix.diagonal fun i => c (d i)) := by
  classical
  let θ := matrixTranspose c n
  obtain ⟨H, hH, hρH⟩ := exists_hermitianGram_of_matrixInvolution c hn hc ρ hρ
  let r := involutionRingHom c
  have hG (i j : Fin n) : r ((H : A) i j) = (H : A) j i :=
    congrFun (congrFun hH j) i
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap F C).injective
  obtain ⟨P, a, hP, hdiag, -, -⟩ :=
    Langlands.Sesquilinear.exists_congr_diagonal_of_hermitian (c := r) two_ne_zero
      c.apply_apply hG
  have hdet : IsUnit (P.map r).det := by
    change IsUnit (r.mapMatrix P).det
    rw [← RingHom.map_det r P]
    exact (isUnit_iff_ne_zero.mpr hP).map r
  let Q : Aˣ := ((Matrix.isUnit_iff_isUnit_det _).mpr hdet).unit
  let U : A := Q
  let V : A := ((Q⁻¹ : Aˣ) : A)
  have hU : U = P.map r := rfl
  have hD : θ U * (H : A) * U = Matrix.diagonal a := by
    have hθ : θ U = P.transpose := by
      ext i j
      rw [matrixTranspose_apply, hU, Matrix.map_apply, Matrix.transpose_apply]
      exact c.apply_apply _
    rw [hθ, hU]
    exact hdiag
  have hUV : U * V = 1 := Units.mul_inv Q
  have hθVU : θ V * θ U = 1 := by rw [← θ.apply_mul, hUV, θ.apply_one]
  have hG' : (H : A) * U = θ V * Matrix.diagonal a := by
    rw [← hD, ← mul_assoc (θ V), ← mul_assoc (θ V), hθVU, one_mul]
  refine ⟨Q, fun d => ?_⟩
  let Δ := Matrix.diagonal d
  let Δc := Matrix.diagonal (fun i => c (d i))
  have hθΔ : θ Δ = Δc := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [θ, Δ, Δc]
    · simp [θ, Δ, Δc, hij, Ne.symm hij]
  have hcomm : Δc * Matrix.diagonal a = Matrix.diagonal a * Δc := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)
  apply (Units.isUnit H).mul_left_cancel
  rw [hρH, AlgebraInvolution.adjoint_apply]
  change (H : A) * (((H⁻¹ : Aˣ) : A) * θ (U * Δ * V) * (H : A)) =
    (H : A) * (U * Δc * V)
  calc
    _ = θ V * Δc * (θ U * (H : A)) := by
      rw [← mul_assoc, ← mul_assoc (H : A), Units.mul_inv, one_mul,
        θ.apply_mul, θ.apply_mul, hθΔ]
      simp only [mul_assoc]
    _ = θ V * Δc * (θ U * (H : A) * U) * V := by
      simp only [mul_assoc, hUV, mul_one]
    _ = (θ V * Matrix.diagonal a) * Δc * V := by
      rw [hD, mul_assoc (θ V) Δc, hcomm, ← mul_assoc (θ V)]
    _ = _ := by rw [← hG']; simp only [mul_assoc]

end Langlands.BaseChange.Unitary
