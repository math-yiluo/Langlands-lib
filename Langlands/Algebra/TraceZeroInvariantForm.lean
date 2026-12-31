import Langlands.Algebra.TraceZeroInvariantFormStatement
import Langlands.Algebra.InvariantMatrixPairing
import Mathlib.Tactic.Abel

/-! # Trace transfer for invariant forms on special linear Lie algebras -/

noncomputable section
universe u
namespace Langlands.CentralSimple
open Module

variable {K E V : Type u} [Field K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module K V] [IsScalarTower K E V]

private theorem end_transfer (B : End E V →ₗ[K] End E V →ₗ[K] K)
    (hs : ∀ X Y, B X Y = B Y X)
    (hi : ∀ X Y Z, B (X * Y - Y * X) Z = B X (Y * Z - Z * Y)) :
    ∃ l : E →ₗ[K] K, ∀ X Y : End E V, LinearMap.trace E V X = 0 →
      B X Y = l (LinearMap.trace E V (X * Y)) := by
  let b := Module.finBasis E V
  let e := LinearMap.toMatrixAlgEquiv b
  let f := e.symm.toLinearMap.restrictScalars K
  have ht (X : End E V) : LinearMap.trace E V X = (e X).trace :=
    LinearMap.trace_eq_matrix_trace E b X
  obtain ⟨l, hl⟩ := InvariantMatrixPairing.exists_transfer (B.compl₁₂ f f)
    (fun _ _ => hs _ _) (by
      intro X Y Z
      change B (e.symm (X * Y - Y * X)) (e.symm Z) = B (e.symm X) (e.symm (Y * Z - Z * Y))
      simp only [map_sub e.symm, map_mul e.symm]
      exact hi _ _ _)
  refine ⟨l, fun X Y hX => ?_⟩
  have h := hl (e X) (e Y) ((ht X).symm.trans hX)
  change B (e.symm (e X)) (e.symm (e Y)) = _ at h
  rw [e.symm_apply_apply, e.symm_apply_apply, ← map_mul, ← ht] at h
  exact h

omit [FiniteDimensional E V] [Module K V] [IsScalarTower K E V] in
private theorem sub_scalar_commutator (X Y : End E V) (a b : E) :
    (X - a • 1) * (Y - b • 1) - (Y - b • 1) * (X - a • 1) = X * Y - Y * X := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub, smul_smul,
    mul_comm b a]
  abel

/-- Nonzero symmetric invariant pairings on trace-zero endomorphisms are transfers
of the trace pairing along surjective linear functionals. -/
theorem traceZeroInvariantForm : TraceZeroInvariantFormStatement.{u} := by
  intro K E V _ _ _ _ _ _ _ _ _ S B hB hs hi
  cases subsingleton_or_nontrivial V with
  | inl h =>
    apply (hB _).elim
    ext x y
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply]
  | inr h =>
    let tr := LinearMap.trace E V
    let a := (finrank E V : E)⁻¹
    have hn : (finrank E V : E) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt finrank_pos)
    let P : End E V →ₗ[E] End E V := LinearMap.id - tr.smulRight (a • 1 : End E V)
    have hP (X : End E V) : P X = X - (tr X * a) • 1 := by
      change X - tr X • a • (1 : End E V) = _
      rw [smul_smul]
    have hmem (X : End E V) : P X ∈ S := by
      change tr (P X) = 0
      rw [hP, map_sub, map_smul, smul_eq_mul, mul_assoc]
      have h1 : tr 1 = (finrank E V : E) := LinearMap.trace_one E V
      rw [h1, inv_mul_cancel₀ hn, mul_one, sub_self]
    let p := (P.codRestrict S hmem).restrictScalars K
    have hfix (x : S) : p x.val = x := by
      apply Subtype.ext
      change P x.val = x.val
      have hx : tr x.val = 0 := x.property
      rw [hP, hx, zero_mul, zero_smul, sub_zero]
    have hc (X Y : End E V) : (p (X * Y - Y * X)).val =
        (p X).val * (p Y).val - (p Y).val * (p X).val := by
      change P (X * Y - Y * X) = P X * P Y - P Y * P X
      have ht : tr (X * Y - Y * X) = 0 := by
        rw [map_sub, LinearMap.trace_mul_comm E X Y, sub_self]
      rw [hP, ht, zero_mul, zero_smul, sub_zero, hP, hP, sub_scalar_commutator]
    obtain ⟨l, hl⟩ := end_transfer (B.compl₁₂ p p) (fun _ _ => hs _ _)
      (fun X Y Z => hi _ _ _ _ _ (hc X Y) (hc Y Z))
    have heq (x y : S) : B x y = l (tr (x.val * y.val)) := by
      have he := hl x.val y.val x.property
      rw [LinearMap.compl₁₂_apply, hfix, hfix] at he
      exact he
    refine ⟨l, ?_, heq⟩
    have hnz : ∃ z, l z ≠ 0 := by
      by_contra! hz
      apply hB
      ext x y
      exact (heq x y).trans (hz _)
    obtain ⟨z, hz⟩ := hnz
    intro k
    refine ⟨(k / l z) • z, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz]

end Langlands.CentralSimple
