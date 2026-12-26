import Langlands.Algebra.PolynomialFamilies
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Weak limits of polynomial families

A family `C i` of vectors in a complex vector space tends weakly to `C₀` if `φ (C i)` tends to
`φ C₀` for every linear form `φ`. Polynomial functions and polynomial families preserve weak
limits, weak limits are unique, and in a space of endomorphisms of a finite-dimensional space weak
convergence can be tested on vectors. -/

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Langlands.Algebra

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ι : Type*}

/-- `C i` tends weakly to `C₀` along `l`: every linear form of `C i` tends to its value at
`C₀`. -/
def WeakTendsto (C : ι → E) (l : Filter ι) (C₀ : E) : Prop :=
  ∀ φ : Module.Dual ℂ E, Tendsto (fun i => φ (C i)) l (𝓝 (φ C₀))

variable {C : ι → E} {l : Filter ι} {C₀ : E}

/-- Polynomial functions preserve weak limits. -/
theorem WeakTendsto.tendsto_polyFunctions (h : WeakTendsto C l C₀) {p : E → ℂ}
    (hp : p ∈ polyFunctions ℂ E) : Tendsto (fun i => p (C i)) l (𝓝 (p C₀)) := by
  let S : Subalgebra ℂ (E → ℂ) :=
    { carrier := {p | Tendsto (fun i => p (C i)) l (𝓝 (p C₀))}
      mul_mem' := fun {p p'} (hp : Tendsto _ _ _) (hp' : Tendsto _ _ _) => by
        show Tendsto (fun i => p (C i) * p' (C i)) l (𝓝 (p C₀ * p' C₀))
        exact hp.mul hp'
      add_mem' := fun {p p'} (hp : Tendsto _ _ _) (hp' : Tendsto _ _ _) => by
        show Tendsto (fun i => p (C i) + p' (C i)) l (𝓝 (p C₀ + p' C₀))
        exact hp.add hp'
      algebraMap_mem' := fun c => by
        show Tendsto (fun i => algebraMap ℂ (E → ℂ) c (C i)) l (𝓝 (algebraMap ℂ (E → ℂ) c C₀))
        simp only [Pi.algebraMap_apply]
        exact tendsto_const_nhds }
  have hle : polyFunctions ℂ E ≤ S := polyFunctions_le fun φ => h φ
  exact hle hp

/-- Polynomial families preserve weak limits. -/
theorem WeakTendsto.polyFamilies {M : Type*} [AddCommGroup M] [Module ℂ M]
    (h : WeakTendsto C l C₀) {f : E → M} (hf : f ∈ polyFamilies ℂ E M) :
    WeakTendsto (fun i => f (C i)) l (f C₀) := fun Φ =>
  h.tendsto_polyFunctions (mem_polyFunctions_of_mem_polyFamilies (comp_mem_polyFamilies Φ hf))

/-- Linear maps preserve weak limits. -/
theorem WeakTendsto.map {F : Type*} [AddCommGroup F] [Module ℂ F] (h : WeakTendsto C l C₀)
    (g : E →ₗ[ℂ] F) : WeakTendsto (fun i => g (C i)) l (g C₀) := fun φ => h (φ ∘ₗ g)

/-- Weak limits are unique. -/
theorem WeakTendsto.unique [l.NeBot] {C₁ : E} (h : WeakTendsto C l C₀)
    (h' : WeakTendsto C l C₁) : C₀ = C₁ := by
  have hφ : ∀ φ : Module.Dual ℂ E, φ (C₀ - C₁) = 0 := fun φ => by
    rw [map_sub, tendsto_nhds_unique (h φ) (h' φ), sub_self]
  exact sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ (C₀ - C₁)).mp hφ)

theorem WeakTendsto.add {D : ι → E} {D₀ : E} (h : WeakTendsto C l C₀)
    (h' : WeakTendsto D l D₀) : WeakTendsto (fun i => C i + D i) l (C₀ + D₀) := fun φ => by
  simpa only [map_add] using (h φ).add (h' φ)

theorem WeakTendsto.smul (h : WeakTendsto C l C₀) (c : ℂ) :
    WeakTendsto (fun i => c • C i) l (c • C₀) := fun φ => by
  simpa only [map_smul, smul_eq_mul] using (h φ).const_mul c

theorem weakTendsto_const (x : E) : WeakTendsto (fun _ : ι => x) l x := fun _ =>
  tendsto_const_nhds

theorem WeakTendsto.congr' {D : ι → E} (h : WeakTendsto C l C₀) (hCD : ∀ᶠ i in l, C i = D i) :
    WeakTendsto D l C₀ := fun φ =>
  (h φ).congr' (hCD.mono fun i hi => by rw [hi])

/-- Finite combinations of fixed vectors with convergent coefficients converge weakly. -/
theorem weakTendsto_sum_smul {κ : Type*} (s : Finset κ) {c : ι → κ → ℂ} {c₀ : κ → ℂ}
    (hc : ∀ k ∈ s, Tendsto (fun i => c i k) l (𝓝 (c₀ k))) (y : κ → E) :
    WeakTendsto (fun i => ∑ k ∈ s, c i k • y k) l (∑ k ∈ s, c₀ k • y k) := fun φ => by
  simp only [map_sum, map_smul, smul_eq_mul]
  exact tendsto_finsetSum _ fun k hk => (hc k hk).mul_const _

/-- A fixed vector with a convergent coefficient converges weakly. -/
theorem weakTendsto_smul_const {c : ι → ℂ} {c₀ : ℂ} (hc : Tendsto c l (𝓝 c₀)) (y : E) :
    WeakTendsto (fun i => c i • y) l (c₀ • y) := fun φ => by
  simp only [map_smul, smul_eq_mul]
  exact hc.mul_const _

/-- Weak convergence in a subspace follows from weak convergence in the ambient space. -/
theorem WeakTendsto.of_coe {W : Submodule ℂ E} {D : ι → W} {D₀ : W}
    (h : WeakTendsto (fun i => (D i : E)) l (D₀ : E)) : WeakTendsto D l D₀ := by
  obtain ⟨π, hπ⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hπz : ∀ z : W, π (z : E) = z := fun z => LinearMap.congr_fun hπ z
  intro φ
  have h' := h (φ ∘ₗ π)
  simp only [LinearMap.coe_comp, Function.comp_apply, hπz] at h'
  exact h'

/-- In the endomorphisms of a finite-dimensional space, weak convergence can be tested on
vectors. -/
theorem weakTendsto_of_forall_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {C : ι → Module.End ℂ V} {C₀ : Module.End ℂ V}
    (h : ∀ x : V, WeakTendsto (fun i => C i x) l (C₀ x)) : WeakTendsto C l C₀ := by
  intro Φ
  let b := Module.finBasis ℂ V
  let ψ : Fin (Module.finrank ℂ V) → V →ₗ[ℂ] ℂ := fun k =>
    { toFun := fun v => Φ ((b.coord k).smulRight v)
      map_add' := fun v w => by
        rw [← map_add]
        congr 1
        ext x
        simp [smul_add]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← map_smul]
        congr 1
        ext x
        simp [smul_smul, mul_comm] }
  have hdecomp : ∀ D : Module.End ℂ V, Φ D = ∑ k, ψ k (D (b k)) := by
    intro D
    have hD : D = ∑ k, (b.coord k).smulRight (D (b k)) := by
      ext x
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply,
        Module.Basis.coord_apply]
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      simp only [map_smul]
    conv_lhs => rw [hD]
    rw [map_sum]
    rfl
  simp only [hdecomp]
  exact tendsto_finsetSum _ fun k _ => h (b k) (ψ k)

end Langlands.Algebra
