import Langlands.Stabilization.Ordinary.Spectral.FiniteSeparation
import Langlands.Stabilization.Ordinary.Spectral.LevelElimination
import Langlands.Stabilization.Ordinary.Spectral.LeviTruncation

/-! # Elimination using finite residual support and the full comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscreteDomain DiscretePowers Multiplier TestRestrictions

universe w u v
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  {P : Parameters.{w,u,v} A} {i : ι} {M : (A.site i).data.Level} {τ : ℝ}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (Z : Representatives ρ (P.Ω i))

/-- On a single original test, require finite support at each radius and
transport for every multiplier. The signed full comparison is estimated
and has total sum zero. The subtracted family consists of proper Levi terms. -/
def FiniteTransportAt (M : (A.site i).data.Level) (L : ℝ → M.Tests → ℂ) (f : M.Tests) : Prop :=
  P.FiniteResidual i (extend M f) ∧
  ∃ (u : (V → ℂ) → M.Tests) (D : ℝ → (V → ℂ) → ℂ) (r : ℝ),
    Transports Z M f u ∧ LeviExpansion ρ r D ∧ Estimate ρ (fun t g => L t (u g) - D t g) ∧
    ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → HasSum (fun t : ℝ≥0 => L t (u g) - D t g) 0

/-- Choose a common width for the proper Levi expansions and the tail estimate
at any prescribed nonnegative radius. -/
theorem FiniteTransportAt.atRadius {Z : Representatives ρ (P.Ω i)} {L : ℝ → M.Tests → ℂ}
    {f : M.Tests} (h : FiniteTransportAt Z M L f) (hn : P.NullThrough (A.rank i)) (hτ : 0 ≤ τ) :
    ∃ (u : (V → ℂ) → M.Tests) (r k : ℝ), 0 < k ∧ ActsOn Z M f u ∧
      LeviEstimate ρ r k τ (fun t g => L t (u g)) := by
  obtain ⟨u, D, r, ht, hd, he, hz⟩ := h.2
  obtain ⟨r', k, hk, hest⟩ := (hd.eventually_estimate he hz hτ).exists
  exact ⟨u, r', k, hk, ht.actsOn hn, hest⟩

variable [Fintype W] (R : P.Radii) {B : Type*} [DecidableEq B] [Fintype B]
  {H : B → Type*} [∀ v, AddCommGroup (H v)] [∀ v, Module ℂ (H v)]
  {p : MultilinearMap ℂ H M.Tests} {allowed : (∀ v, H v) → Prop}

theorem difference_on_products_of_finite (Q : ProductConditions p allowed (fun _ : Empty => 0))
    (hsep : ∀ f ∈ Q.restricted ⊤, FiniteTransportAt Z M (fun t => A.differenceAt i t M) f)
    (hn : P.NullThrough (A.rank i)) (hτ : 0 ≤ τ) (ω : P.Ω i) (hω : R.height i ω = τ)
    (hloc : Q.Spectra (P.differenceForm i τ M ω)) (f : M.Tests) (hf : f ∈ products p allowed) :
    P.differenceSliceAt i τ M f ω = 0 := by
  have he : (⊤ : Submodule ℂ M.Tests) = ⨅ _ : Empty, LinearMap.ker (0 : M.Tests →ₗ[ℂ] ℂ) := by
    simp
  refine LinearMap.mem_ker.mp (Q.eliminate he hloc ?_ (show f ∈ products p allowed ⊓ ⊤ from
    ⟨hf, Submodule.mem_top⟩))
  intro g hg
  have h := hsep g hg
  obtain ⟨_, _, _, hk, hu, he⟩ := h.atRadius hn hτ
  exact differenceSliceAt_zero_of_finite R hk h.1 hu he ω hω

theorem stable_on_products_of_finite (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (N : Model M) (hN : N.basis.stablyNull = N.basis.regularStableKernel)
    (Q : ProductConditions p allowed N.stableRow)
    (hsep : ∀ f ∈ Q.restricted N.unstable, FiniteTransportAt Z M (fun t => A.stableAt i hq t M) f)
    (hn : P.NullThrough (A.rank i)) (hτ : 0 ≤ τ) (ω : P.Ω i) (hω : R.height i ω = τ)
    (hloc : Q.Spectra (P.stableForm i hq τ M ω)) (f : M.Tests) (hf : f ∈ products p allowed)
    (hu : f ∈ N.unstable) : P.stableSliceAt i hq τ M f ω = 0 := by
  refine LinearMap.mem_ker.mp (Q.eliminate (N.unstable_eq_rows hN) hloc ?_ (show
    f ∈ products p allowed ⊓ N.unstable from ⟨hf, hu⟩))
  intro g hg
  have h := hsep g hg
  obtain ⟨_, _, _, hk, ha, he⟩ := h.atRadius hn hτ
  exact stableSliceAt_zero_of_finite R hq hk h.1 ha he ω hω

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
