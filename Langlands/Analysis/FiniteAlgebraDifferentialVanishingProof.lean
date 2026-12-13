import Langlands.Analysis.FiniteAlgebraDifferentialVanishingStatement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Finiteness.Basic

/-! # Vanishing by a differentiation eigenvector -/

set_option autoImplicit false

open Filter Topology

namespace Langlands.Analysis

universe u v w

private theorem finite_range_of_cofinite_annihilator
    {A : Type u} [CommRing A] [Algebra ℂ A] {B : Type v} [CommRing B] [Algebra ℂ B]
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (p : A →ₐ[ℂ] B) (hp : p.Finite) (I : Ideal A) (hI : Module.Finite ℂ (A ⧸ I))
    (T : B →ₗ[ℂ] V) (hT : ∀ a ∈ I, ∀ b : B, T (p a * b) = 0) :
    FiniteDimensional ℂ (LinearMap.range T) := by
  let _ : Algebra A B := p.toRingHom.toAlgebra
  have hmodule : Module.Finite A B := hp
  obtain ⟨n, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hmodule.fg_top
  let L (i : Fin n) : A →ₗ[ℂ] V := T.comp ((LinearMap.mulRight ℂ (b i)).comp p.toLinearMap)
  let J := I.restrictScalars ℂ
  have hJ : Module.Finite ℂ (A ⧸ J) := hI
  let Q (i : Fin n) := J.liftQ (L i) (fun a ha => hT a ha (b i))
  let F := ⨆ i, LinearMap.range (Q i)
  have hle : LinearMap.range T ≤ F := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Submodule.span A (Set.range b) := hb.symm ▸ Submodule.mem_top
    suffices ∀ a : A, T (p a * x) ∈ F by simpa using this 1
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact fun a => (le_iSup (fun j => LinearMap.range (Q j)) i : _ ≤ F)
        (show T (p a * b i) ∈ LinearMap.range (Q i) from ⟨J.mkQ a, rfl⟩)
    | zero => simp
    | add x y _ _ ihx ihy =>
      intro a
      rw [mul_add, map_add]
      exact F.add_mem (ihx a) (ihy a)
    | smul c y _ ih =>
      intro a
      change T (p a * (p c * y)) ∈ F
      rw [← mul_assoc, ← map_mul]
      exact ih _
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private theorem eigenfunction_eq_zero_of_decay (f : ℝ → ℂ) (c : ℂ)
    (hd : ∀ t, HasDerivAt f (c • f t) t)
    (hpos : Tendsto f atTop (𝓝 0)) (hneg : Tendsto f atBot (𝓝 0)) : f = 0 := by
  have hsq (t : ℝ) : HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (c.re * ‖f t‖ ^ 2)) t := by
    have h := (hd t).norm_sq
    rw [real_inner_eq_re_inner ℂ, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
    simpa [← Complex.ofReal_pow] using h
  funext t
  have hle : ‖f t‖ ^ 2 ≤ 0 := by
    rcases le_total 0 c.re with h | h
    · have hmono := monotone_of_hasDerivAt_nonneg hsq (fun s =>
        mul_nonneg (by norm_num) (mul_nonneg h (sq_nonneg _)))
      have ht : Tendsto (fun s => ‖f s‖ ^ 2) atTop (𝓝 0) := by simpa using hpos.norm.pow 2
      exact ge_of_tendsto ht ((eventually_ge_atTop t).mono fun _ hs => hmono hs)
    · have hmono := antitone_of_hasDerivAt_nonpos hsq (fun s =>
        mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)))
      have ht : Tendsto (fun s => ‖f s‖ ^ 2) atBot (𝓝 0) := by simpa using hneg.norm.pow 2
      exact ge_of_tendsto ht ((eventually_le_atBot t).mono fun _ hs => hmono hs)
  simpa using le_antisymm hle (sq_nonneg _)

/-- A finite family closed under differentiation and decaying at both ends vanishes. -/
theorem finiteAlgebraDifferentialVanishing : FiniteAlgebraDifferentialVanishingStatement.{u,v} := by
  intro A _ _ B _ _ p hp I hI T hT z hd hpos hneg
  have hfin := finite_range_of_cofinite_annihilator p hp I hI T hT
  cases subsingleton_or_nontrivial (LinearMap.range T) with
  | inl h =>
    apply LinearMap.ext
    intro b
    exact congrArg Subtype.val (Subsingleton.elim (T.rangeRestrict b) 0)
  | inr h =>
    obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
    let D : Module.End ℂ (LinearMap.range T) :=
      T.rangeRestrict.comp ((LinearMap.mulLeft ℂ z).comp s)
    obtain ⟨c, hc⟩ := D.exists_eigenvalue
    obtain ⟨f, hf⟩ := hc.exists_hasEigenvector
    have hsf : T (s f) = f.val := congrArg Subtype.val (LinearMap.congr_fun hs f)
    have hef : T (z * s f) = c • f.val := congrArg Subtype.val hf.apply_eq_smul
    rw [← hsf] at hef
    have hzero := eigenfunction_eq_zero_of_decay (T (s f)) c
      (fun t => by simpa only [hef, Pi.smul_apply] using hd (s f) t) (hpos _) (hneg _)
    exact (hf.2 (Subtype.ext (hsf.symm.trans hzero))).elim

end Langlands.Analysis
