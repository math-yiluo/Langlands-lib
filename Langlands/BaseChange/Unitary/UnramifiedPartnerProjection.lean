import Langlands.Algebra.UnramifiedEmbeddingEvaluation
import Langlands.BaseChange.Unitary.AdjointPatternSplitting

/-! # Splitting conjugate coefficients by an unramified evaluation -/

set_option autoImplicit false
noncomputable section

universe u
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.PartnerProjection

open Langlands.Algebra.SeparableTensor

variable {W : Type u} {bar : W → W}
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  {c : ∀ w, E (bar w) →ₐ[R] E w}

/-- The sum with the conjugate is scalar in the whole product. -/
def ScalarTrace (c : ∀ w, E (bar w) →ₐ[R] E w) : Prop :=
  ∀ x : ∀ w, E w, ∃ r : R, ∀ w, x w + c w (x (bar w)) = algebraMap R (E w) r

theorem scalarTrace_of_fixed
    (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
    (h : ∀ x : ∀ w, E w, (∀ w, c w (x (bar w)) = x w) →
      ∃ r : R, ∀ w, x w = algebraMap R (E w) r) : ScalarTrace c := by
  intro x
  apply h (fun w => x w + c w (x (bar w)))
  intro w
  rw [map_add, hc, add_comm]

variable (S : Type u) [CommRing S] [Algebra R S]

theorem ScalarTrace.baseChange [Fintype W] [DecidableEq W] (h : ScalarTrace c) :
    ScalarTrace (E := fun w => S ⊗[R] E w) (bar := bar) (baseChangePartnerConj bar c S) := by
  intro x
  obtain ⟨y,rfl⟩ := (Algebra.TensorProduct.piRight R S S E).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul s y =>
    obtain ⟨r, hr⟩ := h y
    refine ⟨r • s, fun w => ?_⟩
    change s ⊗ₜ[R] y w + s ⊗ₜ[R] c w (y (bar w)) = (r • s) ⊗ₜ[R] (1 : E w)
    rw [← TensorProduct.tmul_add, hr, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  | add x y hx hy =>
    obtain ⟨r,hr⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨r + t, fun w => ?_⟩
    simp only [map_add, Pi.add_apply]
    rw [add_add_add_comm, hr, ht]

variable {S}

private theorem conjugate_zero [IsDomain R] {i : W} (π : E i →ₐ[R] R)
    (hne : ∃ x : ∀ w, E w, π (x i) ≠ π (c i (x (bar i))))
    (e : ∀ w, E w) (hs : ∀ (x : ∀ w, E w) w,
      e w * algebraMap R (E w) (π (x i)) = e w * x w) : π (c i (e (bar i))) = 0 := by
  obtain ⟨x,hx⟩ := hne
  have h := congrArg (π.comp (c i)) (hs x (bar i))
  rw [map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply] at h
  exact Classical.byContradiction fun hn => hx (mul_left_cancel₀ hn h)

/-- A graph element with distinct conjugate is exchanged with its complement
whenever the trace is scalar. -/
private theorem exchange_of_trace [IsDomain R] (h : ScalarTrace c) {i : W} (π : E i →ₐ[R] R)
    (hne : ∃ x : ∀ w, E w, π (x i) ≠ π (c i (x (bar i))))
    (e : ∀ w, E w) (he : π (e i) = 1) (hs : ∀ (x : ∀ w, E w) w,
      e w * algebraMap R (E w) (π (x i)) = e w * x w) (w : W) : c w (e (bar w)) = 1 - e w := by
  obtain ⟨r,hr⟩ := h e
  have h₁ := congrArg π (hr i)
  rw [map_add, he, conjugate_zero π hne e hs, add_zero, AlgHom.commutes,
    Algebra.algebraMap_self_apply] at h₁
  rw [eq_sub_iff_add_eq, add_comm, hr, ← h₁, map_one]

variable [Fintype W] [DecidableEq W] [IsDomain S] {i : W} [Algebra.FormallyUnramified R (E i)] [Algebra.EssFiniteType R (E i)]

/-- One embedding separating a coefficient from its conjugate suffices, including
when the two evaluations are supported on different indices. -/
theorem nonempty_of_unramified (h : ScalarTrace c) (φ : E i →ₐ[R] S)
    (hne : ∃ x : ∀ w, E w, φ (x i) ≠ φ (c i (x (bar i)))) :
    Nonempty (PartnerProjection (E := fun w => S ⊗[R] E w) (bar := bar)
      (baseChangePartnerConj bar c S)) := by
  obtain ⟨a,ha,hs⟩ := exists_evaluation_element φ
  let e : ∀ w, S ⊗[R] E w := Pi.single i a
  let π := AlgHom.liftEquiv R S (E i) S φ
  have ea : e i = a := by simp [e]
  have he : π (e i) = 1 := (congrArg π ea).trans ha
  have ho : ∀ w, w ≠ i → e w = 0 := fun _ hw => Pi.single_eq_of_ne hw _
  have heval (x : ∀ w, S ⊗[R] E w) (w : W) :
      e w * algebraMap S (S ⊗[R] E w) (π (x i)) = e w * x w := by
    by_cases hw : w = i
    · subst w
      rw [ea]
      exact hs _
    · rw [ho w hw, zero_mul, zero_mul]
  refine ⟨⟨i,π,e,he,ho,exchange_of_trace (h.baseChange S) π ?_ e he heval,heval⟩⟩
  obtain ⟨x,hx⟩ := hne
  refine ⟨fun w => (1 : S) ⊗ₜ[R] x w, ?_⟩
  change (1 : S) * φ (x i) ≠ 1 * φ (c i (x (bar i)))
  simpa only [one_mul] using hx

end Langlands.BaseChange.Unitary.PartnerProjection
