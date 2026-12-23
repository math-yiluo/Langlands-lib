import Langlands.Stabilization.Ordinary.Spectral.RecursiveBounds
import Langlands.Stabilization.Ordinary.Spectral.SliceComparison
import Langlands.Stabilization.Ordinary.Spectral.LeviSelection

/-! # Separation at one parameter in the two discrete comparisons -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

open Filter
open scoped Classical NNReal Topology SchwartzMap
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {r k τ : ℝ}

namespace Multiplier

/-- Approximation of a finite sum containing radius `τ` by proper Levi height
expansions. The finite sets, twisting spaces and constant may depend on the
cutoff, but must be fixed before the support radius or test is chosen. -/
def LeviEstimate (ρ : W →* V ≃ₗᵢ[ℝ] V) (r k τ : ℝ) (B : ℝ → (V → ℂ) → ℂ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∃ S : Finset ℝ, τ ∈ S ∧ (∀ t ∈ S, 0 ≤ t) ∧
    ∃ (C : ℝ) (J : Type) (Y : J → Type) (_ : ∀ j, NormedAddCommGroup (Y j))
      (_ : ∀ j, InnerProductSpace ℝ (Y j)) (_ : ∀ j, FiniteDimensional ℝ (Y j))
      (_ : ∀ j, MeasurableSpace (Y j)) (_ : ∀ j, BorelSpace (Y j)) (_ : ∀ j, Nontrivial (Y j))
      (I : J → Type) (s : Finset J) (M : ∀ j, LeviFamily ρ r (Y j))
      (t : ∀ j, Finset (I j)) (c : ∀ j, I j → ℂ) (F : ∀ j, I j → Y j → ℂ),
      (∀ j ∈ s, ∀ i ∈ t j, ∃ f : 𝓢(Y j, ℂ), ∀ y, f y = F j i y) ∧
      ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → ∀ U : ℝ, 0 < U →
        (∀ y : HermitianStrip ρ r, R ≤ ‖Complex.imCLM.comp y.z‖ → ‖laplace g y.z‖ ≤ U) →
        ‖(∑ a ∈ S, B a g) - ∑ j ∈ s, (M j).atZero (t j) (c j) (F j) g‖ ≤
          C * Real.exp (k * N) * U

/-- Compare the two limits at a single cutoff large enough for the chosen peak. -/
theorem LeviEstimate.zero [Finite W] {x : HermitianStrip ρ r} {B : ℝ → (V → ℂ) → ℂ}
    (h : LeviEstimate ρ r k τ B) (hk : 0 < k) (A : Selection x k) (d : ℝ → ℂ)
    (hd : ∀ a, 0 ≤ a → Tendsto (fun n => B a (A.power n)) atTop (𝓝 (d a)))
    (hz : ∀ a, 0 ≤ a → a ≠ τ → d a = 0) : d τ = 0 := by
  obtain ⟨R, hR, S, hτ, hS, C, J, Y, _, _, _, _, _, _, I, s, M, t, c, F, hF, he⟩ :=
    ((eventually_ge_atTop A.cutoff).and h).exists
  have hl := tendsto_finsetSum S fun a ha => hd a (hS a ha)
  rw [Finset.sum_eq_single_of_mem τ hτ (fun a ha hne => hz a (hS a ha) hne)] at hl
  exact tendsto_nhds_unique hl (A.vanish hk hR s M t c F hF (fun g => ∑ a ∈ S, B a g) he)

end Multiplier

namespace DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers Multiplier

universe w u v
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  {P : Parameters.{w,u,v} A} {i : ι} {M : (A.site i).data.Level} {f : M.Tests}
  (R : P.Radii) (Z : Representatives ρ (P.Ω i))
  {size : ∀ j, P.Ω j → ℝ} {u : (V → ℂ) → M.Tests}

/-- One action on finite-level tests, compatible with the scalar at all
nonnegative radii after adelic extension and transfer. -/
def ActsOn (Z : Representatives ρ (P.Ω i)) (M : (A.site i).data.Level) (f : M.Tests)
    (u : (V → ℂ) → M.Tests) : Prop :=
  ∀ t, 0 ≤ t → ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
    P.Lifted (fun κ => laplace g (Z.z κ)) i id t (extend M f) (extend M (u g))

variable [Fintype W]

theorem differenceSliceAt_zero (hr : 0 ≤ r) (hk : 0 < k)
    (hs : P.Supported size i r (extend M f))
    (hz : ∀ κ, ‖Complex.reCLM.comp (Z.z κ)‖ ≤ size i κ)
    (hu : ActsOn Z M f u)
    (he : LeviEstimate ρ r k τ fun t g => A.differenceAt i t M (u g))
    (ω : P.Ω i) (hω : R.height i ω = τ) : P.differenceSliceAt i τ M f ω = 0 := by
  by_contra hn
  have hb := hs.difference Z hz τ ω hn
  obtain ⟨B⟩ := nonempty_selection (Z.point ω r hb) hr k
  apply hn
  refine he.zero hk B (fun t => P.differenceSliceAt i t M f ω) ?_ ?_
  · intro t ht
    exact difference_limit Z B (fun n => extend M (u (B.power n))) (hs.difference Z hz t)
      (fun n hn => hu t ht _ (mul_pos (Nat.cast_pos.mpr hn) B.pos) _ (B.bounded n hn))
  · intro t ht hne
    have h : R.height i ω ≠ t := hω ▸ hne.symm
    by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
    · rw [differenceSliceAt, P.endoscopicSlice_quasi i hq, sub_self]
    · have h0 := R.residual_zero i t ht ω h
      rw [P.residualSlice_eq, R.trace_zero i t ω h, zero_sub, neg_eq_zero] at h0
      rw [differenceSliceAt, endoscopicSlice, ite_eq_right hq, h0, R.trace_zero i t ω h,
        add_zero, sub_self]

theorem stableSliceAt_zero (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (hr : 0 ≤ r) (hk : 0 < k) (hs : P.Supported size i r (extend M f))
    (hz : ∀ κ, ‖Complex.reCLM.comp (Z.z κ)‖ ≤ size i κ)
    (hu : ActsOn Z M f u)
    (he : LeviEstimate ρ r k τ fun t g => A.stableAt i hq t M (u g))
    (ω : P.Ω i) (hω : R.height i ω = τ) : P.stableSliceAt i hq τ M f ω = 0 := by
  by_contra hn
  have hb := hs.residual Z hz τ ω hn
  obtain ⟨B⟩ := nonempty_selection (Z.point ω r hb) hr k
  apply hn
  refine he.zero hk B (fun t => P.stableSliceAt i hq t M f ω) ?_ ?_
  · intro t ht
    exact residual_limit Z B (fun n => extend M (u (B.power n))) (hs.residual Z hz t)
      (fun n hn => hu t ht _ (mul_pos (Nat.cast_pos.mpr hn) B.pos) _ (B.bounded n hn))
  · intro t ht hne
    rw [stableSliceAt, R.residual_zero i t ht ω (hω ▸ hne.symm)]
    rfl

end DiscreteInduction.Diagram.Parameters
end Langlands.Stabilization.Ordinary.Spectral
