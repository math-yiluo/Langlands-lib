import Langlands.BaseChange.Unitary.SimilitudeDiagonalCentralizer
import Langlands.BaseChange.Unitary.SimilitudeEllipticDiagonal
import Langlands.Algebra.CentralSimple.UnitarySplitPlace

/-! # Regular elliptic powers in a nonsplit similitude group -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.CentralSimple.UnitaryPoints Langlands.CentralSimple.UnitarySplitPlace
open Langlands.Shimura Langlands.Shimura.FiniteUnitary
open Langlands.Shimura.AlgebraInvolution.SchemeModel

namespace Langlands.BaseChange.Unitary

variable {F C A J : Type} [Field F] [CharZero F] [Field C] [Algebra F C]
  [FiniteDimensional F C] [Ring A] [Algebra F A] [Fintype J] {n l : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) C

private theorem diagonal_commutant {d : Fin n → C} (hd : Function.Injective d)
    (a : M) (h : Commute (Matrix.diagonal d) a) : Matrix.diagonal (fun i => a i i) = a := by
  ext i j
  by_cases hij : i = j
  · subst j
    exact Matrix.diagonal_apply_eq _ _
  rw [Matrix.diagonal_apply_ne _ hij]
  have he := congrFun (congrFun h.eq i) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (a i j)] at he
  exact (by_contra fun hne => hij (hd (mul_right_cancel₀ (Ne.symm hne) he)))

private theorem conjugatedDiagonal_commutant (Q : Mˣ) {d : Fin n → C}
    (hd : Function.Injective d) (a : M) (h : Commute (conjugatedDiagonal Q d) a) :
    a ∈ Set.range (conjugatedDiagonal Q) := by
  let b := conjAlgHom Q⁻¹ a
  have hb : conjAlgHom Q b = a := by
    simp only [b, conjAlgHom_apply, inv_inv, mul_assoc, Units.mul_inv, mul_one]
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have he : Commute (Matrix.diagonal d) b := by
    apply conjAlgHom_injective Q
    rw [map_mul, map_mul, hb]
    exact h.eq
  refine ⟨fun i => b i i, ?_⟩
  change conjAlgHom Q (Matrix.diagonal (fun i => b i i)) = a
  rw [diagonal_commutant hd b he, hb]

variable (c : AlgebraInvolution F C) (σ : AlgebraInvolution F A)

/-- The diagonal unit with norm-one entries, viewed as a similitude of multiplier one. -/
def diagonalUnitSimilitude (j : (Fin n → C) →ₐ[F] A)
    (hc : ∀ d, j (fun i => c (d i)) = σ (j d))
    (d : Fin n → C) (hd : ∀ i, d i * c (d i) = 1) : σ.similitudes := by
  have he : d * (fun i => c (d i)) = 1 := funext hd
  have h : j d * j (fun i => c (d i)) = 1 := by rw [← map_mul, he, map_one]
  let u : Aˣ := ⟨j d, j (fun i => c (d i)), h, by rw [← map_mul, mul_comm, he, map_one]⟩
  refine ⟨(u, 1), (σ.mem_similitudes_iff _).mpr ?_⟩
  change j d * σ (j d) = algebraMap F A 1
  rw [← hc, h, map_one]

/-- In a maximal-Witt matrix chart over a field with nontrivial involution,
there is a similitude whose prescribed positive power is regular elliptic. -/
theorem exists_regularElliptic_power (b : Module.Basis J F A) (hn : 0 < n) (hl : 0 < l)
    (hc : ∃ t, c t ≠ t) (q : A ≃ₐ[F] M)
    (hq : ∀ x, q (σ x) = maxWittAdjoint c n (q x)) :
    ∃ x : σ.similitudes, IsSimilitudeRegular (scalarTorus b σ) true
      ((affinePointsEquiv b σ (CommAlgCat.of F F)).symm (σ.diagonalPoints F (x ^ l))) := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨Q, hQ⟩ := exists_diagonal_involutionChart c hn hc (maxWittAdjoint c n)
    (adjoint_algebraMap c (maxWittUnit n) (maxWittGram_selfAdjoint c n))
  let j := q.symm.toAlgHom.comp ((conjugatedDiagonal Q).restrictScalars F)
  have hj (d : Fin n → C) : q (j d) = conjugatedDiagonal Q d := q.apply_symm_apply _
  have hi : Function.Injective j := by
    intro d e h
    have he := congrArg q h
    rw [hj, hj] at he
    exact Matrix.diagonal_injective (conjAlgHom_injective Q he)
  have hjc (d : Fin n → C) : j (fun i => c (d i)) = σ (j d) := by
    apply q.injective
    rw [hj, hq, hj]
    exact (hQ d).symm
  obtain ⟨d, hd, hdl⟩ := exists_normOne_with_injective_pow c hc n l hl
  let x := diagonalUnitSimilitude c σ j hjc d hd
  refine ⟨x, isSimilitudeRegular_of_diagonalCentralizer c σ b (x ^ l) j hc hjc hi ?_⟩
  intro a
  rw [σ.mem_similitudeCentralizerAlgebra_iff, map_pow, Units.val_pow_eq_pow_val]
  change Commute (j d ^ l) a ↔ a ∈ Set.range j
  rw [← map_pow]
  constructor
  · intro h
    have he := h.map q
    rw [hj] at he
    obtain ⟨e, he⟩ := conjugatedDiagonal_commutant Q (d := d ^ l) hdl (q a) he
    exact ⟨e, q.injective ((hj e).trans he)⟩
  · rintro ⟨e, rfl⟩
    exact (Commute.all _ _).map j

end Langlands.BaseChange.Unitary
