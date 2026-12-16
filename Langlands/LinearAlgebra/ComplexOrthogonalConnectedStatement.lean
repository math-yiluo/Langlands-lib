import Langlands.LinearAlgebra.QuadraticReflectionGeneration
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Components of the complex orthogonal group in the topology of pointwise convergence -/

noncomputable section

universe u

namespace Langlands.QuadraticForm

open QuadraticMap

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] (Q : QuadraticForm ℂ V)

/-- All linear isometries of the quadratic form as a set of functions. -/
def actions : Set (V → V) := Set.range (fun g : Q.IsometryEquiv Q => fun x => g x)

/-- The determinant-one locus. -/
def properActions : Set (V → V) :=
  Set.range (fun g : {g : Q.IsometryEquiv Q // g.toLinearEquiv.toLinearMap.det = 1} =>
    fun x => g.val x)

/-- Reflection in a moving nonisotropic vector specializes at any two prescribed normals. -/
theorem preconnected_reflections [FiniteDimensional ℂ V] :
    IsPreconnected (Set.range fun z : {z : V // Q z ≠ 0} =>
      fun v => reflection Q z z.property v) := by
  apply isPreconnected_of_forall_pair
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  let d := y.val - x.val
  let w := fun t : ℂ => x.val + t • d
  let s := {t : ℂ | Q (w t) ≠ 0}
  have h₀ : w 0 = x.val := by simp [w]
  have h₁ : w 1 = y.val := by simp [w, d]
  have hq (t : ℂ) : Q (w t) = Q x.val + t * t * Q d + t * polar Q x.val d := by
    rw [show w t = x.val + t • d from rfl, QuadraticMap.map_add (⇑Q), Q.map_smul,
      polar_smul_right, smul_eq_mul, smul_eq_mul]
  have hs : IsPreconnected s := by
    let p : Polynomial ℂ := Polynomial.C (Q x.val) + Polynomial.X * Polynomial.X *
        Polynomial.C (Q d) + Polynomial.X * Polynomial.C (polar Q x.val d)
    have he (t : ℂ) : p.eval t = Q (w t) := by simp [p, hq]; exact mul_comm _ _
    have hfin : Set.Finite {t : ℂ | Q (w t) = 0} := by
      by_contra h
      have hp : p = 0 := Polynomial.eq_of_infinite_eval_eq p 0
        (by simp only [he, Polynomial.eval_zero]; exact h)
      exact x.property (by rw [← h₀, ← he, hp, Polynomial.eval_zero])
    exact (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) hfin.countable).isPreconnected
  let f := fun (t : ℂ) (v : V) => v - (polar Q v (w t) / Q (w t)) • w t
  have hc : ContinuousOn f s := by
    have hw : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
    have hQ : Continuous fun t => Q (w t) := by
      simp_rw [hq]
      fun_prop
    apply continuousOn_pi.mpr
    intro v
    have hv : Continuous fun t => polar Q v (w t) :=
      (Q.polarBilin v).continuous_of_finiteDimensional.comp hw
    exact continuousOn_const.sub (((hv.continuousOn.div hQ.continuousOn fun _ ht => ht)).smul
      hw.continuousOn)
  refine ⟨f '' s, ?_, ⟨0, show Q (w 0) ≠ 0 from h₀.symm ▸ x.property, ?_⟩,
    ⟨1, show Q (w 1) ≠ 0 from h₁.symm ▸ y.property, ?_⟩, hs.image f hc⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨w t, ht⟩, funext fun v => reflection_apply _ _ _ _⟩
  · funext v; simp only [f, h₀, reflection_apply]
  · funext v; simp only [f, h₁, reflection_apply]

/-- Determinants take just sign values, by parity of a reflection word. -/
theorem det_sign_of_isometry [FiniteDimensional ℂ V] (hQ : Q.polarBilin.Nondegenerate)
    (g : Q.IsometryEquiv Q) :
    g.toLinearEquiv.toLinearMap.det = 1 ∨ g.toLinearEquiv.toLinearMap.det = -1 := by
  let : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  obtain ⟨l, rfl⟩ := exists_reflectionWord Q hQ g
  rw [det_reflectionWord]
  exact neg_one_pow_eq_or ℂ _

/-- Connectedness and the component criterion for a regular complex quadratic form. -/
def ComplexOrthogonalConnectedStatement : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (Q : QuadraticForm ℂ V), Q.polarBilin.Nondegenerate →
      connectedComponentIn (actions Q) id = properActions Q


end Langlands.QuadraticForm
