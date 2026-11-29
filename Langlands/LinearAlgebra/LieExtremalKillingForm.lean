import Mathlib.Algebra.Lie.CartanCriterion

/-! # Extremal coefficients and the Killing form -/

namespace Langlands.Lie

universe u v

variable {k : Type u} {V : Type v} [Field k] [LieRing V] [LieAlgebra k V]

/-- For a nonzero extremal vector, vanishing of a nondegenerate symmetric invariant form
implies vanishing of its extremal coefficient. -/
theorem extremal_coefficient_eq_zero_of_invariantForm {B : LinearMap.BilinForm k V}
    (hB : B.SeparatingLeft) (hsym : ∀ x y, B x y = B y x)
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    {x : V} (hx : x ≠ 0) {c : V →ₗ[k] k} (hc : ∀ y, ⁅x, ⁅x, y⁆⁆ = c y • x)
    {y : V} (hy : B x y = 0) : c y = 0 := by
  have hex : ∃ z : V, B x z ≠ 0 := by
    by_contra! h
    exact hx (hB x h)
  obtain ⟨z, hz⟩ := hex
  have had (s t : V) : B ⁅x, s⁆ t = -B s ⁅x, t⁆ := by
    rw [← lie_skew x s, map_neg, LinearMap.neg_apply, hinv]
  have h := calc
    B ⁅x, ⁅x, y⁆⁆ z = -B ⁅x, y⁆ ⁅x, z⁆ := had _ _
    _ = B y ⁅x, ⁅x, z⁆⁆ := by rw [had, neg_neg]
  rw [hc y, hc z, map_smul, LinearMap.smul_apply, map_smul, hsym y x,
    hy, smul_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_right hz

/-- Killing-orthogonality to a nonzero extremal vector implies vanishing of its
extremal coefficient in a finite-dimensional semisimple Lie algebra. -/
def LieExtremalKillingOrthogonalityStatement : Prop :=
  ∀ (k : Type u) (V : Type v) [Field k] [CharZero k] [LieRing V] [LieAlgebra k V]
    [FiniteDimensional k V] [LieAlgebra.HasTrivialRadical k V],
    ∀ (x : V) (c : V →ₗ[k] k), x ≠ 0 → (∀ t, ⁅x, ⁅x, t⁆⁆ = c t • x) →
    ∀ y, killingForm k V x y = 0 → c y = 0

theorem lieExtremalKillingOrthogonality : LieExtremalKillingOrthogonalityStatement.{u, v} := by
  intro k V _ _ _ _ _ _ x c hx hc y hy
  exact extremal_coefficient_eq_zero_of_invariantForm
    (LieAlgebra.IsKilling.killingForm_nondegenerate k V).1
    (LieModule.traceForm_comm k V V) (LieModule.traceForm_apply_lie_apply k V V) hx hc hy

/-- A semilinear bracket-preserving equivalence transports the Killing form by its
coefficient automorphism. -/
theorem killingForm_apply_semilinear [FiniteDimensional k V] (τ : k ≃+* k)
    (σ : letI := RingHomInvPair.of_ringEquiv τ
      letI := RingHomInvPair.symm (τ : k →+* k) (τ.symm : k →+* k)
      V ≃ₛₗ[(τ : k →+* k)] V)
    (hσ : ∀ x y, σ ⁅x, y⁆ = ⁅σ x, σ y⁆) (x y : V) :
    killingForm k V (σ x) (σ y) = τ (killingForm k V x y) := by
  classical
  let := RingHomInvPair.of_ringEquiv τ
  let := RingHomInvPair.symm (τ : k →+* k) (τ.symm : k →+* k)
  let b := Module.finBasis k V
  let b' := Module.Basis.ofRepr (σ.symm.trans (b.repr.trans
    (Finsupp.mapRange.linearEquiv τ.toSemilinearEquiv)))
  have hb' (z : V) (i : Fin (Module.finrank k V)) : b'.repr (σ z) i = τ (b.repr z i) := by
    change (Finsupp.mapRange.linearEquiv τ.toSemilinearEquiv (b.repr (σ.symm (σ z)))) i = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hvec (i : Fin (Module.finrank k V)) : b' i = σ (b i) := by
    apply b'.repr.injective
    simp only [Module.Basis.repr_self]
    ext j
    rw [hb', Module.Basis.repr_self]
    by_cases h : i = j <;> simp [h]
  simp only [killingForm_apply_apply]
  rw [LinearMap.trace_eq_matrix_trace k b', LinearMap.trace_eq_matrix_trace k b,
    AddMonoidHom.map_trace]
  congr 1
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, hvec]
  simp only [LieAlgebra.ad_apply, ← hσ, hb']

end Langlands.Lie
