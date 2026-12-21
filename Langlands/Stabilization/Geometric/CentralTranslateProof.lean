import Langlands.Stabilization.Geometric.CentralTranslate
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Isolating a central translate by commuting test operators -/

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Geometric

/-- In a commutative algebra of operators, split the identity into multiples of
powers of the two shifts. The shift powers act last on a test vector. -/
private theorem splitShiftPowers {E : Type*} [AddCommGroup E] [Module ℂ E]
    {R : Type*} [CommRing R] [Algebra ℂ R] (ρ : R →ₐ[ℂ] Module.End ℂ E)
    (t : R) {a b : ℂ} (hab : a ≠ b) (m n : ℕ) :
    ∃ P : R, ∃ U V : Module.End ℂ E,
      (ρ t - a • 1) ^ m * U + ρ P = 1 ∧ ρ P = (ρ t - b • 1) ^ n * V := by
  have h : IsCoprime (t - algebraMap ℂ R a) (t - algebraMap ℂ R b) := by
    obtain ⟨r, hr⟩ := isUnit_iff_exists_inv'.mp
      ((sub_ne_zero.mpr hab).isUnit.map (algebraMap ℂ R))
    refine ⟨-r, r, ?_⟩
    rw [neg_mul, neg_add_eq_sub, ← mul_sub, sub_sub_sub_cancel_left, ← map_sub, hr]
  obtain ⟨u, v, huv⟩ := h.pow (m := m) (n := n)
  rw [mul_comm u, mul_comm v] at huv
  refine ⟨(t - algebraMap ℂ R b) ^ n * v, ρ u, ρ v, ?_, ?_⟩
  · simpa only [map_add, map_mul, map_pow, map_sub,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one] using congrArg ρ huv
  · rw [map_mul, map_pow, map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

/-- Separate the contributing translates on the orbit of each test, then
recover the coefficients by independence at a single translate. -/
theorem centralTranslate (E : Type u) [AddCommGroup E] [Module ℂ E]
    (Z : Type v) (J : Type w) (A : Subalgebra ℂ (Module.End ℂ E))
    (D : Z → J → (E →ₗ[ℂ] ℂ)) (c : Z → J →₀ ℂ)
    (hfinite : ∀ f : E, {z | ∃ T : A, ∃ j ∈ (c z).support, D z j (T.val f) ≠ 0}.Finite)
    (hsep : ∀ z y : Z, z ≠ y →
      ∃ (T : A) (a b : ℂ) (m n : ℕ), (∀ U : A, Commute T U) ∧ a ≠ b ∧
        (∀ j ∈ (c z).support, ∀ f : E, D z j (((T.val - a • 1) ^ m) f) = 0) ∧
        (∀ j ∈ (c y).support, ∀ f : E, D y j (((T.val - b • 1) ^ n) f) = 0)) :
    CentralTranslateStatement E Z J A D c hfinite hsep := by
  let ρ : Subalgebra.center ℂ A →ₐ[ℂ] Module.End ℂ E := A.val.comp (Subalgebra.center ℂ A).val
  -- On a prescribed finite set of competitors the same product works on every test.
  have separate (z : Z) (s : Set Z) (hs : s.Finite) (hz : z ∉ s) :
      ∃ Q : Subalgebra.center ℂ A,
        (∀ j ∈ (c z).support, ∀ g, D z j (ρ Q g) = D z j g) ∧
        ∀ y ∈ s, ∀ j ∈ (c y).support, ∀ g, D y j (ρ Q g) = 0 := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨1, fun _ _ _ => rfl, fun _ hy => hy.elim⟩
    | @insert y s _ _ ih =>
      have hzy : z ≠ y := fun e => hz (Set.mem_insert_iff.mpr (.inl e))
      obtain ⟨Q, hQz, hQs⟩ := ih (fun h => hz (Set.mem_insert_of_mem y h))
      obtain ⟨T, a, b, m, n, hT, hab, ha, hb⟩ := hsep z y hzy
      let t : Subalgebra.center ℂ A := ⟨T, Subalgebra.mem_center_iff.mpr fun U => (hT U).symm⟩
      obtain ⟨P, U, V, hsum, hP⟩ := splitShiftPowers ρ t hab m n
      refine ⟨Q * P, ?_, ?_⟩
      · intro j hj g
        rw [map_mul, Module.End.mul_apply, hQz j hj]
        have he := congrArg (fun L : Module.End ℂ E => D z j (L g)) hsum
        change D z j ((((T.val - a • 1) ^ m) (U g)) + ρ P g) = D z j g at he
        rwa [map_add, ha j hj, zero_add] at he
      · intro x hx j hj g
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · rw [mul_comm Q, map_mul, hP, Module.End.mul_apply, Module.End.mul_apply]
          exact hb j hj _
        · rw [map_mul, Module.End.mul_apply, hQs x hx j hj]
  have isolate (z : Z) (f : E) : ∃ T : A,
      (∀ j ∈ (c z).support, D z j (T.val f) = D z j f) ∧
      ∀ y : Z, y ≠ z → ∀ j ∈ (c y).support, D y j (T.val f) = 0 := by
    obtain ⟨Q, hQz, hQs⟩ := separate z (_ \ {z}) (hfinite f).sdiff (fun h => h.2 rfl)
    refine ⟨Q.val, fun j hj => hQz j hj f, ?_⟩
    intro y hy j hj
    by_contra h
    exact h (hQs y ⟨⟨Q.val, j, hj, h⟩, hy⟩ j hj f)
  refine ⟨isolate, ?_⟩
  intro hind hvanish
  funext z
  apply hind z
  rw [Pi.zero_apply, map_zero]
  apply LinearMap.ext
  intro f
  obtain ⟨T, hkeep, hkill⟩ := isolate z f
  have hv := hvanish (T.val f)
  rw [finsum_eq_single _ z] at hv
  · rw [LinearMap.zero_apply, ← hv]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun j hj => by rw [hkeep j hj]
  · intro y hy
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.smul_apply]
    exact Finset.sum_eq_zero fun j hj => by rw [hkill y hy j hj, smul_zero]

end Langlands.Stabilization.Geometric
