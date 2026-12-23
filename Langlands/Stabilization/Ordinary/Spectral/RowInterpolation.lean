import Langlands.Stabilization.Ordinary.Spectral.RowElimination
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

/-! # Interpolation by rank-one operators preserving orbital rows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Langlands.Stabilization.Ordinary.Spectral

open Function

namespace Interpolation

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {I : Type*} [Fintype I]

/-- A sufficient condition for interpolating `e` by pairs in `D`.
The test endomorphism runs in the opposite direction to each rank-one map. -/
def Criterion (D : Set ((E →ₗ[ℂ] ℂ) × E)) (e : E →ₗ[ℂ] E) : Prop :=
  ∀ L : E →ₗ[ℂ] E, (∀ d ∈ D, d.1 (L d.2) = 0) → IsNilpotent (e.comp L)

omit [Fintype I] in
private theorem reverse_nilpotent (U : (I → ℂ) →ₗ[ℂ] E) (V : E →ₗ[ℂ] (I → ℂ))
    (h : IsNilpotent (U.comp V)) : IsNilpotent (V.comp U) := by
  have hp (n : ℕ) (a : I → ℂ) :
      ((V.comp U) ^ (n + 1)) a = V (((U.comp V) ^ n) (U a)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      rfl
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, LinearMap.ext fun a => ?_⟩
  rw [hp, hn, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- Interpolate on an arbitrary finite family, with no finiteness hypothesis on `E`. -/
theorem Criterion.interpolate {D : Set ((E →ₗ[ℂ] ℂ) × E)} {e : E →ₗ[ℂ] E}
    (h : Criterion D e) (x : I → E) :
    (fun i => e (x i)) ∈ Submodule.span ℂ ((fun d : (E →ₗ[ℂ] ℂ) × E =>
      fun i => d.1 (x i) • d.2) '' D) := by
  classical
  by_contra hmem
  obtain ⟨ψ, hne, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
  let U : (I → ℂ) →ₗ[ℂ] E := LinearMap.lsum ℂ (fun _ : I => ℂ) ℂ
    (fun i => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (x i))
  let V : E →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun i =>
    ψ.comp (LinearMap.single ℂ (fun _ : I => E) i)
  have heq (a : I → E) : ψ a = ∑ i, V (a i) i := by
    conv => lhs; rw [← Finset.univ_sum_single a, map_sum]
    rfl
  have hn : IsNilpotent ((e.comp U).comp V) := by
    apply h (U.comp V)
    intro d hd
    have h0 : ψ (fun i => d.1 (x i) • d.2) = 0 := by
      change ψ _ ∈ (⊥ : Submodule ℂ ℂ)
      rw [← hψ]
      exact ⟨_, Submodule.subset_span ⟨d, hd, rfl⟩, rfl⟩
    rw [heq] at h0
    simpa only [LinearMap.comp_apply, U, LinearMap.lsum_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, LinearMap.smulRight_apply, LinearMap.id_apply, map_sum, map_smul,
      Pi.smul_apply, smul_eq_mul, mul_comm] using h0
  have ht := (LinearMap.isNilpotent_trace_of_isNilpotent (reverse_nilpotent _ _ hn)).eq_zero
  apply hne
  rw [heq]
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I), LinearMap.toMatrix_eq_toMatrix',
    Matrix.trace] at ht
  simpa only [Matrix.diag_apply, LinearMap.toMatrix'_apply, LinearMap.comp_apply, U,
    LinearMap.lsum_piSingle, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul] using ht

end Interpolation

variable {V : Type*} [DecidableEq V] {H : V → Type*} [∀ v, AddCommGroup (H v)]
  [∀ v, Module ℂ (H v)] {T : Type*} [AddCommGroup T] [Module ℂ T] {Δ : Type*}
  {p : MultilinearMap ℂ H T} {P : (∀ v, H v) → Prop} {R : Δ → T →ₗ[ℂ] ℂ}
  {v : V} {K : Submodule ℂ (H v)} {par : Set (Submodule ℂ (H v))}

/-- Admissible pairs of a coefficient and an output vector at one place.
The witnessing subspace permits variation of the output vector. -/
def replacementPairs (p : MultilinearMap ℂ H T) (P : (∀ v, H v) → Prop)
    (R : Δ → T →ₗ[ℂ] ℂ) (v : V) (K : Submodule ℂ (H v))
    (par : Set (Submodule ℂ (H v))) : Set ((H v →ₗ[ℂ] ℂ) × H v) :=
  {d | ∃ A : Submodule ℂ (H v), d.2 ∈ A ∧ (A ≤ K ∨ A ∈ par) ∧
    PreservesRows p R v d.1 A ∧
      ∀ f, P f → d.1 (f v) ≠ 0 → ∀ y ∈ A, P (update f v y)}

/-- Assemble the interpolated pieces, for example the height components.
The finite sum need agree with the identity only on the given list. -/
theorem localExpansion_of_criterion {B : Type*} (e : B → H v →ₗ[ℂ] H v)
    (h : ∀ b, Interpolation.Criterion (replacementPairs p P R v K par) (e b))
    (hsum : ∀ s : Finset (H v), (∀ x ∈ s, ∃ f, P f ∧ f v = x) →
      ∃ t : Finset B, ∀ x ∈ s, ∑ b ∈ t, e b x = x) :
    LocalExpansion p P R v K par := by
  classical
  intro s hs
  obtain ⟨t, ht⟩ := hsum s hs
  let x : s → H v := Subtype.val
  let D := replacementPairs p P R v K par
  let F := fun d : (H v →ₗ[ℂ] ℂ) × H v => fun i => d.1 (x i) • d.2
  have hx : x ∈ Submodule.span ℂ (F '' D) := by
    have he : (∑ b ∈ t, fun i => e b (x i)) = x := by
      funext i
      rw [Finset.sum_apply]
      exact ht _ i.property
    exact he ▸ (Submodule.sum_mem (Submodule.span ℂ (F '' D))
      (t := t) fun b _ => (h b).interpolate x)
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp hx
  have hp (j : u) : j.val ∈ D := hu j.property
  unfold D replacementPairs at hp
  simp only [Set.mem_ofPred_eq] at hp
  choose A hA using hp
  let r := (Fintype.equivFin u).symm
  refine ⟨Fin (Fintype.card u), inferInstance, fun j => c (r j) • (r j).val.2,
    fun j => (r j).val.1, fun j => A (r j), ?_, ?_⟩
  · intro a ha
    have hval := congrFun hc (⟨a, ha⟩ : s)
    rw [Finset.sum_apply, ← r.sum_comp] at hval
    simpa only [Pi.smul_apply, F, x, smul_smul, mul_comm] using hval
  · intro j
    exact ⟨(A (r j)).smul_mem _ (hA (r j)).1, (hA (r j)).2⟩

end Langlands.Stabilization.Ordinary.Spectral
