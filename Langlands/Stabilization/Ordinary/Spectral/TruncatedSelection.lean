import Langlands.Stabilization.Ordinary.Spectral.LaplaceSelection

/-! # Selection under a multiplier estimate at a fixed cutoff -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj Topology ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} {r k : ℝ} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

namespace Multiplier

/-- Powers of a peaking transform, represented by actual tests and controlled
outside a single imaginary cutoff. The index zero is immaterial. -/
structure Selection (x : HermitianStrip ρ r) (k : ℝ) where
  N : ℝ
  pos : 0 < N
  cutoff : ℝ
  a : V → ℂ
  test : BoundedTest ρ N a
  one : laplace a x.z = 1
  le : ∀ y : HermitianStrip ρ r, ‖laplace a y.z‖ ≤ 1
  lt : ∀ y : HermitianStrip ρ r, (¬ ∃ w : W, w • y = x) → ‖laplace a y.z‖ < 1
  power : ℕ → V → ℂ
  bounded : ∀ n : ℕ, 0 < n → BoundedTest ρ (n * N) (power n)
  scalar : ∀ n : ℕ, 0 < n → ∀ z, laplace (power n) z = laplace a z ^ n
  tail : ∀ n : ℕ, 0 < n → ∀ y : HermitianStrip ρ r, cutoff ≤ ‖Complex.imCLM.comp y.z‖ →
    ‖laplace (power n) y.z‖ ≤ Real.exp (-2 * (k * N)) ^ n

theorem nonempty_selection [Fintype W] (x : HermitianStrip ρ r) (hr : 0 ≤ r) (k : ℝ) :
    Nonempty (Selection x k) := by
  obtain ⟨N, hN, a, ha, hone, hle, hlt⟩ := x.peak
  obtain ⟨R, hR⟩ := HermitianStrip.powers_tail hr ha (Real.exp_pos (-2 * (k * N)))
  choose! g hg he hu using hR
  exact ⟨⟨N, hN, R, a, ha, hone, hle, hlt, g, hg, he, hu⟩⟩

variable {x : HermitianStrip ρ r}

/-- Apply the estimate with a positive upper bound on the transform beyond
`R`. The estimate need only hold at this one cutoff. -/
theorem Selection.error (A : Selection x k) (hk : 0 < k) {R C : ℝ} (hR : A.cutoff ≤ R)
    (err : (V → ℂ) → ℂ)
    (hest : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → ∀ U : ℝ, 0 < U →
      (∀ y : HermitianStrip ρ r, R ≤ ‖Complex.imCLM.comp y.z‖ → ‖laplace g y.z‖ ≤ U) →
      ‖err g‖ ≤ C * Real.exp (k * N) * U) :
    Tendsto (fun n => err (A.power n)) atTop (𝓝 0) := by
  refine error_limit (C := C) (mul_pos hk A.pos) ?_
  intro n hn
  rw [show (n : ℝ) * (k * A.N) = k * (n * A.N) by ring]
  exact hest _ (mul_pos (Nat.cast_pos.mpr hn) A.pos) _ (A.bounded n hn) _
    (pow_pos (Real.exp_pos _) _) (fun y hy => A.tail n hn y (hR.trans hy))

end Multiplier

namespace DiscretePowers

open Multiplier
universe w
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  componentAffineHom

variable {Ω : Type*} (Z : Representatives ρ Ω) {D : DiscreteSystem.{w} G}
  (c : ∀ i, InfChar D i → Ω) (L : D.Level) (f : Tuples L)

/-- A finite sum of actual radius-restricted traces on a fixed level. -/
def truncated (S : Finset ℝ) (g : L.Tests) : ℂ := ∑ t ∈ S, discreteAt D L t g

variable {ω : Ω} {hω : ∀ v, (Z.z ω v).re ≤ r * ‖v‖}
  (A : Selection (Z.point ω r hω) k)

/-- The operator for each convolution power may be chosen separately. Its
scalar law on the summands of the trace suffices. -/
theorem power_limit (t : ℝ) (Q : ℕ → Operators D)
    (hb : ∀ κ, slice c L t (input L f) κ ≠ 0 → ∀ v, (Z.z κ v).re ≤ r * ‖v‖)
    (hs : ∀ n, 0 < n → ScalarLaw (Q n) t (fun π => laplace (A.power n) (Z.z (label c π))))
    (he : ∀ g, L.Estimated t g) :
    Tendsto (fun n => discreteAt D L t (transform L (Q n) 1 f)) atTop
      (𝓝 (slice c L t (input L f) ω)) := by
  let b (κ : Ω) := laplace A.a (Z.z κ)
  have hp (n : ℕ) (hn : 0 < n) : ScalarLaw (Q n) t (fun π => b (label c π) ^ n) := by
    simpa only [A.scalar n hn, b] using hs n hn
  have hq : ScalarLaw (Q 1) t (fun π => b (label c π)) := by
    simpa only [pow_one] using hp 1 one_pos
  have hlt (κ : Ω) (hne : κ ≠ ω) (hκ : slice c L t (input L f) κ ≠ 0) : ‖b κ‖ < 1 :=
    A.lt (Z.point κ r (hb κ hκ)) fun h => hne (Z.eq_of_orbit h)
  apply (slice_limit c L t (Q 1) b f (fun _ => he _) hq ω A.one hlt).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (discreteAt_eq_of_power c L f t (Q 1) (Q n) n b hq (hp n hn) (he _) (he _) (he _)).symm

/-- Selection for a single fixed truncation of the ordinary discrete trace. -/
theorem truncated_limit (S : Finset ℝ) (height : Ω → ℝ)
    (hc : ∀ i ν, height (c i ν) =
      infinitesimalRadius F (G.component i).G (D.component i).data.induction.hsmooth
        (D.component i).data.frame ν) (hS : height ω ∈ S)
    (Q : ℕ → Operators D)
    (hb : ∀ t ∈ S, ∀ κ, slice c L t (input L f) κ ≠ 0 → ∀ v, (Z.z κ v).re ≤ r * ‖v‖)
    (hs : ∀ t ∈ S, ∀ n, 0 < n →
      ScalarLaw (Q n) t (fun π => laplace (A.power n) (Z.z (label c π))))
    (he : ∀ t ∈ S, ∀ g, L.Estimated t g) :
    Tendsto (fun n => truncated L S (transform L (Q n) 1 f)) atTop
      (𝓝 (slice c L (height ω) (input L f) ω)) := by
  have h := tendsto_finsetSum S fun t ht => power_limit Z c L f A t Q (hb t ht) (hs t ht) (he t ht)
  rw [Finset.sum_eq_single_of_mem _ hS (fun t ht hne =>
    slice_eq_zero_of_radius c L t _ (he t ht _) height hc ω (Ne.symm hne))] at h
  exact h

/-- At any sufficiently large fixed cutoff, a comparison term satisfying
the multiplier estimate has limit the selected ordinary contribution. -/
theorem comparison_limit (hk : 0 < k) {R C : ℝ} (hR : A.cutoff ≤ R)
    (S : Finset ℝ) (height : Ω → ℝ)
    (hc : ∀ i ν, height (c i ν) =
      infinitesimalRadius F (G.component i).G (D.component i).data.induction.hsmooth
        (D.component i).data.frame ν) (hS : height ω ∈ S)
    (Q : (V → ℂ) → Operators D)
    (hb : ∀ t ∈ S, ∀ κ, slice c L t (input L f) κ ≠ 0 → ∀ v, (Z.z κ v).re ≤ r * ‖v‖)
    (hs : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → ∀ t ∈ S,
      ScalarLaw (Q g) t (fun π => laplace g (Z.z (label c π))))
    (he : ∀ t ∈ S, ∀ g, L.Estimated t g)
    (B : (V → ℂ) → ℂ)
    (hest : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → ∀ U : ℝ, 0 < U →
      (∀ y : HermitianStrip ρ r, R ≤ ‖Complex.imCLM.comp y.z‖ → ‖laplace g y.z‖ ≤ U) →
      ‖B g - truncated L S (transform L (Q g) 1 f)‖ ≤ C * Real.exp (k * N) * U) :
    Tendsto (fun n => B (A.power n)) atTop (𝓝 (slice c L (height ω) (input L f) ω)) := by
  have hl := truncated_limit Z c L f A S height hc hS (fun n => Q (A.power n)) hb
    (fun t ht n hn => hs _ (mul_pos (Nat.cast_pos.mpr hn) A.pos) _ (A.bounded n hn) t ht) he
  have herr := A.error hk hR (fun g => B g - truncated L S (transform L (Q g) 1 f)) hest
  simpa only [sub_add_cancel, zero_add] using herr.add hl

end DiscretePowers
end Langlands.Stabilization.Ordinary.Spectral
