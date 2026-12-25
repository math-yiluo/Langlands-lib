import Langlands.Endoscopy.Generic.SignedTrace

/-! # Orthogonality and trace for the signed adjoint -/

noncomputable section
open scoped Matrix
namespace Langlands.Endoscopy.Generic
open Shimura.KottwitzDual BaseChange
namespace SignedTrace
variable {F E : Type} [Field F] [Field E] [Algebra F E]
  (σ : E ≃ₐ[F] E) (n : ℕ)

private theorem adj_one : signedAdjoint σ n 1 = 1 := by
  change signedAntidiagonal n E * (σ.mapMatrix 1)ᵀ * (signedAntidiagonal n E)ᵀ = 1
  rw [map_one, Matrix.transpose_one, mul_one, signedAntidiagonal_mul_transpose]

private theorem adj_mul (a b : Matrix (Fin n) (Fin n) E) :
    signedAdjoint σ n (a*b) = signedAdjoint σ n b * signedAdjoint σ n a := by
  let J := signedAntidiagonal n E
  change J * (σ.mapMatrix (a*b))ᵀ * Jᵀ = J * (σ.mapMatrix b)ᵀ * Jᵀ * (J * (σ.mapMatrix a)ᵀ * Jᵀ)
  have ht : Jᵀ * J = 1 := signedAntidiagonal_transpose_mul _ _
  rw [map_mul, Matrix.transpose_mul, ← mul_assoc _ (J * _), ← mul_assoc _ J,
    mul_assoc _ Jᵀ J, ht, mul_one]
  simp only [mul_assoc]

private theorem adj_involutive (hσ : σ * σ = 1) : Function.Involutive (signedAdjoint σ n) := by
  let J := signedAntidiagonal n E
  have hJ : σ.mapMatrix J = J := by
    ext i j
    change σ (signedAntidiagonal n E i j) = _
    simp [J, signedAntidiagonal, apply_ite σ]
  have ht (x : Matrix (Fin n) (Fin n) E) : σ.mapMatrix xᵀ = (σ.mapMatrix x)ᵀ := rfl
  have hc : J * Jᵀ = 1 := signedAntidiagonal_mul_transpose _ _
  intro a
  have hx : σ.mapMatrix (σ.mapMatrix a) = a := by
    ext i j
    change (σ * σ) (a i j) = a i j
    rw [hσ]
    rfl
  have hcomm : J * J * a = a * (J * J) := by
    rw [show J * J = _ from signedAntidiagonal_mul_self n E]
    exact (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).eq
  change J * (σ.mapMatrix (J * (σ.mapMatrix a)ᵀ * Jᵀ))ᵀ * Jᵀ = a
  rw [map_mul, map_mul, ht, ht, hJ, hx, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, ← mul_assoc J J,
    ← mul_assoc (J * J) a, hcomm, mul_assoc a, mul_assoc J J, hc, mul_one,
    mul_assoc a, hc, mul_one]

private theorem adj_twist (hσ : σ * σ = 1) (g : GeneralLinear n E) :
    signedAdjoint σ n g.val = ((glTwist σ n hσ g)⁻¹).val := by
  rw [← map_inv, glTwist_apply, map_inv, map_inv]
  rfl

private theorem adj_transpose (X : Matrix (Fin n) (Fin n) E) :
    signedAdjoint σ n Xᵀ = (signedAdjoint σ n X)ᵀ := by
  let J := signedAntidiagonal n E
  have ht : σ.mapMatrix Xᵀ = (σ.mapMatrix X)ᵀ := rfl
  change J * (σ.mapMatrix Xᵀ)ᵀ * Jᵀ = (J * (σ.mapMatrix X)ᵀ * Jᵀ)ᵀ
  rw [ht, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, mul_assoc]

private theorem adj_trace (X : Matrix (Fin n) (Fin n) E) :
    Algebra.trace F E (Matrix.trace (signedAdjoint σ n X)) =
      Algebra.trace F E (Matrix.trace X) := by
  let J := signedAntidiagonal n E
  have hm : Matrix.trace (σ.mapMatrix X) = σ (Matrix.trace X) := by
    rw [Matrix.trace, Matrix.trace, map_sum]; rfl
  have hJ : Jᵀ * J = 1 := signedAntidiagonal_transpose_mul _ _
  change Algebra.trace F E (Matrix.trace (J * (σ.mapMatrix X)ᵀ * Jᵀ)) = _
  rw [Matrix.trace_mul_cycle, hJ, one_mul, Matrix.trace_transpose, hm,
    Algebra.trace_eq_of_algEquiv]

private theorem isSymm (F E : Type) [Field F] [Field E] [Algebra F E] (n : ℕ) :
    (signedTraceForm F E n).IsSymm := by
  constructor
  intro X Y
  exact congrArg (Algebra.trace F E) (Matrix.trace_mul_comm X Y)

private theorem nondegenerate (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (n : ℕ) : (signedTraceForm F E n).Nondegenerate := by
  have hr : (signedTraceForm F E n).SeparatingRight := by
    intro Y hY
    ext i j
    apply (traceForm_nondegenerate F E).2 (Y i j)
    intro a
    have h := hY (Matrix.single j i a)
    change Algebra.trace F E (Matrix.trace (Matrix.single j i a * Y)) = 0 at h
    rw [Matrix.trace_single_mul, smul_eq_mul] at h
    exact h
  refine ⟨?_, hr⟩
  intro X hX
  exact hr X fun Y => ((isSymm F E n).eq Y X).trans (hX Y)

private theorem isometry (X Y : Matrix (Fin n) (Fin n) E) :
    signedTraceForm F E n (signedAdjoint σ n X) (signedAdjoint σ n Y) =
      signedTraceForm F E n X Y := by
  change Algebra.trace F E (Matrix.trace (signedAdjoint σ n X * signedAdjoint σ n Y)) =
    Algebra.trace F E (Matrix.trace (X * Y))
  rw [← adj_mul, adj_trace, Matrix.trace_mul_comm]

end SignedTrace

open SignedTrace in
theorem signedTrace : SignedTraceStatement := by
  intro F E _ _ _ _ _ σ hσ n S B
  refine ⟨adj_one σ n, adj_mul σ n, adj_involutive σ n hσ, adj_transpose σ n,
    adj_twist σ n hσ, isSymm F E n, nondegenerate F E n, isometry σ n, ?_, ?_⟩
  · intro X Y hX hY
    have h : B (S X) (S Y) = B X Y := isometry σ n X Y
    rw [hX, hY, map_neg] at h
    have hz : (2 : F) * B X Y = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp h
    exact (mul_eq_zero.mp hz).resolve_left two_ne_zero
  · intro Z X Y
    change Algebra.trace F E (Matrix.trace ((Z * X - X * Z) * Y)) =
      Algebra.trace F E (Matrix.trace (Z * (X * Y - Y * X)))
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, mul_assoc,
      mul_assoc X, ← mul_assoc Z Y, Matrix.trace_mul_comm (Z * Y)]

end Langlands.Endoscopy.Generic
