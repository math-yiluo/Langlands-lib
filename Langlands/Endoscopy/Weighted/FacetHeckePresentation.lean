import Langlands.Endoscopy.Weighted.FacetHeckePresentationStatement

/-! # The standard elements of the presented Iwahori–Hecke algebra -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Transport

open Nonstandard

universe i x y r w u

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  (t : Transport R k) (v₀ c₀ : ToralPoint D ℚ) (A : Type w) [CommRing A] [Algebra ℝ A]

@[simp] theorem heckeBasis_one : t.heckeBasis v₀ c₀ A 1 = 1 := by
  simpa only [map_one] using!
    RingQuot.mkAlgHom_rel A (HeckeRel.one (t := t) (v₀ := v₀) (c₀ := c₀) (A := A))

theorem heckeBasis_mul (m n : t.iwahoriWeyl v₀)
    (h : t.length c₀ ↑(m * n) = t.length c₀ ↑m + t.length c₀ ↑n) :
    t.heckeBasis v₀ c₀ A m * t.heckeBasis v₀ c₀ A n = t.heckeBasis v₀ c₀ A (m * n) := by
  simpa only [map_mul] using!
    RingQuot.mkAlgHom_rel A (HeckeRel.mul (t := t) (v₀ := v₀) (c₀ := c₀) (A := A) m n h)

theorem heckeBasis_quadratic (s : t.iwahoriWeyl v₀) (hs : t.IsReflection c₀ s) :
    t.heckeBasis v₀ c₀ A s * t.heckeBasis v₀ c₀ A s =
      algebraMap ℝ A (t.param c₀ s - 1) • t.heckeBasis v₀ c₀ A s +
      algebraMap ℝ A (t.param c₀ s) • (1 : t.Hecke v₀ c₀ A) := by
  simpa only [map_mul, map_add, AlgHom.commutes, Algebra.smul_def, mul_one] using!
    RingQuot.mkAlgHom_rel A (HeckeRel.quadratic (t := t) (v₀ := v₀) (c₀ := c₀) (A := A) s hs)

/-- Extending a system of operators satisfying the three presentation relations. -/
theorem existsUnique_heckeHom {B : Type u} [Semiring B] [Algebra A B]
    (T : t.iwahoriWeyl v₀ → B) (h1 : T 1 = 1)
    (hm : ∀ m n : t.iwahoriWeyl v₀, t.length c₀ ↑(m * n : t.iwahoriWeyl v₀) = t.length c₀ ↑m + t.length c₀ ↑n →
      T m * T n = T (m * n))
    (hq : ∀ s : t.iwahoriWeyl v₀, t.IsReflection c₀ s → T s * T s =
      algebraMap ℝ A (t.param c₀ s - 1) • T s + algebraMap ℝ A (t.param c₀ s) • (1 : B)) :
    ∃! φ : t.Hecke v₀ c₀ A →ₐ[A] B, ∀ n, φ (t.heckeBasis v₀ c₀ A n) = T n := by
  have h : ∀ ⦃a b⦄, t.HeckeRel v₀ c₀ A a b → FreeAlgebra.lift A T a = FreeAlgebra.lift A T b := by
    intro a b hab
    cases hab with
    | one => simpa only [FreeAlgebra.lift_ι_apply, map_one] using h1
    | mul m n hmn => simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hm m n hmn
    | quadratic s hs =>
      simpa only [map_mul, map_add, AlgHom.commutes, FreeAlgebra.lift_ι_apply,
        Algebra.smul_def, mul_one] using hq s hs
  refine ⟨RingQuot.liftAlgHom A ⟨FreeAlgebra.lift A T, h⟩, fun n => ?_, fun φ hφ => ?_⟩
  · rw [heckeBasis, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  · apply RingQuot.liftAlgHom_unique
    apply FreeAlgebra.hom_ext
    funext n
    rw [Function.comp_apply, Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
    exact hφ n

/-- Multiplication at a right descent. -/
theorem heckeBasis_mul_descent (n s : t.iwahoriWeyl v₀) (hs : t.IsReflection c₀ s)
    (h : t.length c₀ ↑n = t.length c₀ ↑(n * s) + 1) :
    t.heckeBasis v₀ c₀ A n * t.heckeBasis v₀ c₀ A s =
      algebraMap ℝ A (t.param c₀ s - 1) • t.heckeBasis v₀ c₀ A n +
      algebraMap ℝ A (t.param c₀ s) • t.heckeBasis v₀ c₀ A (n * s) := by
  have hss : s * s = 1 := Subtype.ext hs.1
  have hmul := t.heckeBasis_mul v₀ c₀ A (n * s) s (by rw [mul_assoc, hss, mul_one, hs.2.1, h])
  rw [mul_assoc, hss, mul_one] at hmul
  conv_lhs => lhs; rw [← hmul]
  rw [mul_assoc, t.heckeBasis_quadratic v₀ c₀ A s hs, mul_add, mul_smul_comm, mul_smul_comm,
    mul_one, hmul]

/-- The length rules needed for spanning only involve right multiplication. The
length-zero subgroup need not be trivial or finite. -/
theorem span_heckeBasis
    (hzero : ∀ n z : t.iwahoriWeyl v₀, t.length c₀ z = 0 → t.length c₀ ↑(n * z) = t.length c₀ n)
    (hstep : ∀ n s : t.iwahoriWeyl v₀, t.IsReflection c₀ s →
      t.length c₀ ↑(n * s) = t.length c₀ n + 1 ∨ t.length c₀ n = t.length c₀ ↑(n * s) + 1)
    (hdesc : ∀ n : t.iwahoriWeyl v₀, 0 < t.length c₀ n →
      ∃ s : t.iwahoriWeyl v₀, t.IsReflection c₀ s ∧ t.length c₀ n = t.length c₀ ↑(n * s) + 1) :
    Submodule.span A (Set.range (t.heckeBasis v₀ c₀ A)) = ⊤ := by
  let T := t.heckeBasis v₀ c₀ A
  let M := Submodule.span A (Set.range T)
  have mem (n) : T n ∈ M := Submodule.subset_span (Set.mem_range_self n)
  have extend (s) (hs : ∀ n, T n * T s ∈ M) : ∀ a ∈ M, a * T s ∈ M := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem _ hx => obtain ⟨n, rfl⟩ := hx; exact hs n
    | zero => rw [zero_mul]; exact M.zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact M.add_mem ha hb
    | smul r x _ hx => rw [smul_mul_assoc]; exact M.smul_mem r hx
  have step (s : t.iwahoriWeyl v₀) (hs : t.IsReflection c₀ s) : ∀ a ∈ M, a * T s ∈ M := by
    apply extend
    intro n
    rcases hstep n s hs with h | h
    · rw [show T n * T s = T (n * s) from t.heckeBasis_mul v₀ c₀ A n s (by rw [hs.2.1, h])]
      exact mem _
    · unfold T
      rw [t.heckeBasis_mul_descent v₀ c₀ A n s hs h]
      exact M.add_mem (M.smul_mem _ (mem _)) (M.smul_mem _ (mem _))
  have stable (n : t.iwahoriWeyl v₀) : ∀ a ∈ M, a * T n ∈ M := by
    induction n using WellFounded.induction (measure (fun n : t.iwahoriWeyl v₀ => t.length c₀ n)).wf with
    | h n ih =>
      by_cases hn : t.length c₀ n = 0
      · apply extend
        intro m
        rw [show T m * T n = T (m * n) from t.heckeBasis_mul v₀ c₀ A m n (by rw [hn, add_zero, hzero m n hn])]
        exact mem _
      obtain ⟨s, hs, h⟩ := hdesc n (Nat.pos_of_ne_zero hn)
      have hss : s * s = 1 := Subtype.ext hs.1
      have hmul : T (n * s) * T s = T n := by
        rw [show T (n * s) * T s = T (n * s * s) from
          t.heckeBasis_mul v₀ c₀ A (n * s) s (by rw [mul_assoc, hss, mul_one, hs.2.1, h]),
          mul_assoc, hss, mul_one]
      intro a ha
      rw [← hmul, ← mul_assoc]
      exact step s hs _ (ih (n * s) (show t.length c₀ ↑(n * s) < t.length c₀ n by omega) a ha)
  have all (b : t.Hecke v₀ c₀ A) : ∀ a ∈ M, a * b ∈ M := by
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective A (t.HeckeRel v₀ c₀ A) b
    induction x with
    | grade0 r =>
      intro a ha
      rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
      exact M.smul_mem r ha
    | grade1 n => exact stable n
    | mul x y hx hy =>
      intro a ha
      rw [map_mul, ← mul_assoc]
      exact hy _ (hx _ ha)
    | add x y hx hy =>
      intro a ha
      rw [map_add, mul_add]
      exact M.add_mem (hx a ha) (hy a ha)
  have h1 : (1 : t.Hecke v₀ c₀ A) ∈ M := by rw [← t.heckeBasis_one v₀ c₀ A]; exact mem _
  exact top_unique fun b _ => (one_mul b) ▸ all b 1 h1

end Langlands.Endoscopy.Weighted.Facet.Transport

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r w u

theorem heckePresentation : HeckePresentationStatement.{i,x,y,r,w,u} := by
  intro D R k _ t v₀ c₀ A _ _
  refine ⟨?_, t.span_heckeBasis v₀ c₀ A⟩
  intro B _ _ T h₁ hm hq
  exact t.existsUnique_heckeHom v₀ c₀ A T h₁ hm hq

end Langlands.Endoscopy.Weighted.Facet
