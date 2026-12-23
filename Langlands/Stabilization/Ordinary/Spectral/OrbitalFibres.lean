import Langlands.Stabilization.Ordinary.Spectral.RowFactorization
import Langlands.Stabilization.Ordinary.Spectral.SliceElimination

/-! # Stable rows from products of normalized ordinary orbital integrals -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

open Function
open scoped Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteDomain.Model

universe w
variable {F : Type} [Field F] [NumberField F]
  {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {M : D.Level} {N : Model M}
  {V : Type*} [DecidableEq V] {H : V → Type*} [∀ v, AddCommGroup (H v)]
  [∀ v, Module ℂ (H v)] {p : MultilinearMap ℂ H M.Tests} {v : V}
  {I : Type*} {J : I → Type*} [∀ i, Fintype (J i)]
  {τ : ∀ i, J i → H v →ₗ[ℂ] ℂ} {e : H v →ₗ[ℂ] H v} {X : Submodule ℂ (H v)}

/-- A regular stable class decomposed over a local label `i` and the
remaining ordinary orbits. The equalities concern the lifted integrals. -/
def OrbitProduct (Q : N.basis.RegularNormalization) (p : MultilinearMap ℂ H M.Tests)
    (v : V) (τ : ∀ i, J i → H v →ₗ[ℂ] ℂ) {n : ℕ} (a : Fin n → (∀ w, H w) → ℂ)
    (i : I) (δ : D.ζ.RegularStableClass M.V) : Prop :=
  ∃ r : ↥δ.orbits ≃ J i × Fin n, ∀ c f,
    (Q.lifts δ).value c (N.realize (p f)) = τ i (r c).1 (f v) * a (r c).2 f

/-- On `X` each global class either vanishes term by term or admits a
product description in which the local label can be independently changed. -/
def OrbitalFibres (Q : N.basis.RegularNormalization) (p : MultilinearMap ℂ H M.Tests)
    (v : V) (τ : ∀ i, J i → H v →ₗ[ℂ] ℂ) (X : Submodule ℂ (H v)) : Prop :=
  ∀ δ : D.ζ.RegularStableClass M.V,
    (∀ c y, y ∈ X → ∀ f, (Q.lifts δ).value c (N.realize (p (update f v y))) = 0) ∨
    ∃ (n : ℕ) (a : Fin n → (∀ w, H w) → ℂ),
      (∀ k f y, a k (update f v y) = a k f) ∧
      (∃ i, OrbitProduct Q p v τ a i δ) ∧
      ∀ i, ∃ δ', OrbitProduct Q p v τ a i δ'

variable {Q : N.basis.RegularNormalization}

/-- Recover the scalar for the entire row from the common measure ratio. -/
theorem lifted_sum (Q : N.basis.RegularNormalization) (δ : D.ζ.RegularStableClass M.V) :
    ∃ b : ℂˣ, ∀ f, (b : ℂ) * N.stableRow δ f = ∑ c, (Q.lifts δ).value c (N.realize f) := by
  obtain ⟨b, hb⟩ := DistributionBasis.CommonRatio.value N.basis _ (Q.ratio δ)
  refine ⟨b, fun f => ?_⟩
  simp_rw [hb]
  rw [← Finset.mul_sum, stableRow, LinearMap.comp_apply, DistributionBasis.regularStableSum,
    LinearMap.sum_apply, ← Finset.sum_attach δ.orbits]
  rfl

omit [DecidableEq V] in
theorem OrbitProduct.row {n : ℕ} {a : Fin n → (∀ w, H w) → ℂ} {i : I}
    {δ : D.ζ.RegularStableClass M.V} (h : OrbitProduct Q p v τ a i δ) :
    ∃ b : ℂˣ, ∀ f, (b : ℂ) * N.stableRow δ (p f) = (∑ j, τ i j) (f v) * ∑ k, a k f := by
  obtain ⟨b, hb⟩ := lifted_sum Q δ
  obtain ⟨r, hr⟩ := h
  refine ⟨b, fun f => ?_⟩
  rw [hb, LinearMap.sum_apply]
  simp_rw [hr]
  rw [r.sum_comp (fun z => τ i z.1 (f v) * a z.2 f), Fintype.sum_prod_type,
    Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- The local rows are the sums over ordinary local labels at this height. -/
theorem OrbitalFibres.factors (h : OrbitalFibres Q p v τ X)
    (he : ∀ i j x, τ i j (e x) = τ i j x) :
    FactorsOn p N.stableRow v e X (Set.range fun i => ∑ j, τ i j) := by
  intro δ
  rcases h δ with hz | ⟨n, a, ha, ⟨i, hi⟩, hall⟩
  · left
    obtain ⟨b, hb⟩ := lifted_sum Q δ
    intro y hy f
    apply mul_left_cancel₀ (Units.ne_zero b)
    rw [hb, mul_zero]
    exact Finset.sum_eq_zero fun c _ => hz c y hy f
  obtain ⟨b, hb⟩ := hi.row
  right
  refine ⟨_, ⟨i, rfl⟩, fun f => (b : ℂ)⁻¹ * ∑ k, a k f, ?_, ?_⟩
  · intro y _ f
    apply mul_left_cancel₀ (Units.ne_zero b)
    rw [hb, update_self, mul_left_comm (b : ℂ), mul_inv_cancel_left₀ (Units.ne_zero b)]
    simp only [ha]
  · rintro _ ⟨j, rfl⟩
    obtain ⟨δ', hj⟩ := hall j
    obtain ⟨d, hd⟩ := hj.row
    refine ⟨((b : ℂ)⁻¹ * d) • N.stableRow δ',
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨δ', rfl⟩), fun f => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, mul_assoc, hd, mul_left_comm]
    simp only [LinearMap.sum_apply, he]

end Langlands.Stabilization.Ordinary.Spectral.DiscreteDomain.Model
