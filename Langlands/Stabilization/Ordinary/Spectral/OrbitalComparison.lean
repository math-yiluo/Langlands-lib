import Langlands.Stabilization.Ordinary.Spectral.Torus
import Langlands.Stabilization.Ordinary.Spectral.Elimination
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Comparison on a fixed central slice of a parabolic component -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Spectral

open MeasureTheory

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {X T : Type*} [MeasurableSpace T]
  {μ : Measure T} {e : T → X} {φ : E → X → ℂ}

/-- A linear form represented on the spectral transforms `φ f` by the density `ρ`.
The measure is on the torus before passage to the finite quotient. -/
def FourierDensity (μ : Measure T) (e : T → X) (φ : E → X → ℂ) (J : E →ₗ[ℂ] ℂ)
    (ρ : T → ℂ) : Prop :=
  ∀ f, Integrable (fun t => ρ t * φ f (e t)) μ ∧ J f = ∫ t, ρ t * φ f (e t) ∂μ

/-- Passage from the joint kernel of a finite family of orbital integrals to one
integral with a linear combination of the orbital densities. -/
theorem fourierDensity_of_ker {I : Type*} [Fintype I] {J : I → E →ₗ[ℂ] ℂ} {ρ : I → T → ℂ}
    (hJ : ∀ i, FourierDensity μ e φ (J i) (ρ i)) {L : E →ₗ[ℂ] ℂ}
    (hker : ⨅ i, LinearMap.ker (J i) ≤ LinearMap.ker L) :
    ∃ c : I → ℂ, FourierDensity μ e φ L (fun t => ∑ i, c i * ρ i t) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (mem_span_of_iInf_ker_le_ker hker)
  refine ⟨c, fun f => ?_⟩
  have hint (i : I) (_ : i ∈ Finset.univ) : Integrable (fun t => c i * (ρ i t * φ f (e t))) μ :=
    (hJ i f).1.const_mul (c i)
  simp only [Finset.sum_mul, mul_assoc]
  refine ⟨integrable_finsetSum Finset.univ hint, ?_⟩
  rw [integral_finsetSum Finset.univ hint, ← hc, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [LinearMap.smul_apply, smul_eq_mul, (hJ i f).2, integral_const_mul]

section Comparison

variable [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [PreconnectedSpace T] [BorelSpace T] [μ.IsHaarMeasure] [μ.InnerRegular]

/-- The local comparison for either basis, on one central slice. `hdisc` is the finite
spectral expansion, `horb` supplies the orbital transforms, `hker` is the joint
kernel implication, and `hmul` is the invariant multiplier property of the image. -/
theorem vanishes_on_slice {I R : Type*} [Fintype I] [Fintype R]
    {J : I → E →ₗ[ℂ] ℂ} {ρ : I → T → ℂ} (horb : ∀ i, FourierDensity μ e φ (J i) (ρ i))
    {L : E →ₗ[ℂ] ℂ} (a : R → X) (c : R → ℂ) (hdisc : ∀ f, L f = ∑ r, c r * φ f (a r))
    (W : Type*) [Group W] [Fintype W] [MulAction W X] (χ : X → ℂ)
    (B : Subalgebra ℂ (X → ℂ)) (ha : Torus.AffineCharacters W χ e)
    (hχ : ∀ w : W, (fun x => χ (w • x)) ∈ B) (hi : ∀ w : W, (fun x => (χ (w • x))⁻¹) ∈ B)
    (hmul : ∀ f, ∀ p ∈ B, (∀ (w : W) x, p (w • x) = p x) → ∃ g, φ g = φ f * p)
    (hker : ∀ f, (∀ i, J i f = 0) → L f = 0) : ∀ f, L f = 0 := by
  have hk : ⨅ i, LinearMap.ker (J i) ≤ LinearMap.ker L := by
    intro f hf
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hf ⊢
    exact hker f hf
  obtain ⟨b, hb⟩ := fourierDensity_of_ker horb hk
  intro f
  rw [hdisc]
  refine Torus.sum_eq_zero_of_integral χ a μ e W B (Set.range φ) c _ ha hχ hi ?_ ?_
    (Set.mem_range_self f) (hb f).1
  · rintro _ ⟨g, rfl⟩ p hp hw
    exact hmul g p hp hw
  · rintro _ ⟨g, rfl⟩
    exact (hdisc g).symm.trans (hb g).2

end Comparison

/-- Reassemble the central slices. For each slice it suffices to know the local
comparison on the joint kernel of its chosen orbital integrals. -/
theorem remove_on_component {Y : Type*} {A D : Submodule ℂ E} {L : E →ₗ[ℂ] ℂ}
    (slice : Y → Submodule ℂ E) (hspan : A = ⨆ y, slice y)
    {I : Y → Type*} (J : ∀ y, I y → slice y →ₗ[ℂ] ℂ)
    (hD : ∀ y (f : slice y), (∀ i, J y i f = 0) → (f : E) ∈ D)
    (hcomp : ∀ y, (∀ f : slice y, (∀ i, J y i f = 0) → L f = 0) → ∀ f : slice y, L f = 0)
    (h0 : A ⊓ D ≤ LinearMap.ker L) : A ≤ LinearMap.ker L := by
  rw [hspan] at h0 ⊢
  refine iSup_le fun y f hf => LinearMap.mem_ker.mpr (hcomp y ?_ ⟨f, hf⟩)
  intro g hg
  exact LinearMap.mem_ker.mp (h0 ⟨Submodule.mem_iSup_of_mem y g.property, hD y g hg⟩)

/-- Apply the comparison on every component to the partial linear form obtained by
fixing the other places. This gives the local implication used in the global induction. -/
theorem removeAt_of_comparison {V : Type*} [DecidableEq V] {H : V → Type*}
    [∀ v, AddCommGroup (H v)] [∀ v, Module ℂ (H v)] {G : Type*} [AddCommGroup G] [Module ℂ G]
    (p : MultilinearMap ℂ H G) (L : G →ₗ[ℂ] ℂ) (v : V) (D : Submodule ℂ (H v))
    (par : Set (Submodule ℂ (H v))) {Y : Submodule ℂ (H v) → Type*}
    (slice : ∀ A, Y A → Submodule ℂ (H v)) (hspan : ∀ A ∈ par, A = ⨆ y, slice A y)
    {I : ∀ A, Y A → Type*} (J : ∀ A y, I A y → slice A y →ₗ[ℂ] ℂ)
    (hD : ∀ A ∈ par, ∀ y (x : slice A y), (∀ i, J A y i x = 0) → (x : H v) ∈ D)
    (hcomp : ∀ (f : ∀ w, H w) A, A ∈ par → ∀ y,
      (∀ x : slice A y, (∀ i, J A y i x = 0) → L (p (Function.update f v x)) = 0) →
        ∀ x : slice A y, L (p (Function.update f v x)) = 0) :
    RemoveAt p (LinearMap.ker L) v D par := by
  intro f A hA
  exact remove_on_component (L := L.comp (p.toLinearMap f v)) (slice A) (hspan A hA)
    (J A) (hD A hA) (hcomp f A hA)

end Langlands.Stabilization.Ordinary.Spectral
