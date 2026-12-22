import Langlands.Stabilization.Ordinary.Spectral.HermitianStrip
import Langlands.Stabilization.Ordinary.Spectral.InfinitesimalSlice

/-! # A single archimedean multiplier for selection across radii -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj Topology ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscretePowers

open Multiplier
universe w
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  componentAffineHom

variable {V W Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  (ρ : W →* V ≃ₗᵢ[ℝ] V)

/-- Representatives for Hermitian parameters, with different labels
belonging to different orbits. -/
structure Representatives (Ω : Type*) where
  z : Ω → V →L[ℝ] ℂ
  hermitian : ∀ ω, ∃ w : W, ∀ v, z ω (ρ w v) = -conj (z ω v)
  separates : ∀ ω κ, (∃ w : W, ∀ v, z ω (ρ w v) = z κ v) → ω = κ

variable {ρ} (Z : Representatives ρ Ω) {D : DiscreteSystem.{w} G}
  (c : ∀ i, InfChar D i → Ω) (L : D.Level) (f : Tuples L)

def Representatives.point (ω : Ω) (r : ℝ) (h : ∀ v, (Z.z ω v).re ≤ r * ‖v‖) :
    HermitianStrip ρ r := ⟨Z.z ω, h, Z.hermitian ω⟩

theorem Representatives.eq_of_orbit {ω κ : Ω} {r : ℝ} {hω hκ}
    (h : ∃ w : W, w • Z.point ω r hω = Z.point κ r hκ) : ω = κ := by
  obtain ⟨a, ha⟩ := h
  apply Z.separates
  refine ⟨a⁻¹, fun v => ?_⟩
  have hv := congrArg (fun x : HermitianStrip ρ r => x.z v) ha
  rw [map_inv]
  exact hv

/-- If the scalar of a second operator agrees with a power of the first,
the discrete trace cannot distinguish the two realizations. -/
theorem discreteAt_eq_of_power (t : ℝ) (P Q : Operators D) (n : ℕ) (b : Ω → ℂ)
    (hs : ScalarLaw P t (fun π => b (label c π)))
    (hq : ScalarLaw Q t (fun π => b (label c π) ^ n))
    (he : L.Estimated t (input L f)) (hp : L.Estimated t (transform L P n f))
    (heq : L.Estimated t (transform L Q 1 f)) :
    discreteAt D L t (transform L Q 1 f) = discreteAt D L t (transform L P n f) := by
  rw [← (hasSum_slice c L t _ heq).tsum_eq, ← (hasSum_slice c L t _ hp).tsum_eq]
  apply tsum_congr
  intro ω
  rw [slice_transform c L t Q (fun κ => b κ ^ n) f he hq 1 heq,
    slice_transform c L t P b f he hs n hp, pow_one]

variable [Fintype W] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Choose the test on the entire strip. Only the original nonzero
contributions must have representatives in that strip. -/
theorem exists_selection (r : ℝ) (ω : Ω) (hω : ∀ v, (Z.z ω v).re ≤ r * ‖v‖)
    (hb : ∀ t κ, slice c L t (input L f) κ ≠ 0 → ∀ v, (Z.z κ v).re ≤ r * ‖v‖)
    (hlocal : ∀ N : ℝ, 0 < N → ∀ a : V → ℂ, BoundedTest ρ N a →
      ∃ P : Operators D, ∀ t, ScalarLaw P t (fun π => laplace a (Z.z (label c π)))) :
    ∃ N : ℝ, 0 < N ∧ ∃ a : V → ℂ, BoundedTest ρ N a ∧ laplace a (Z.z ω) = 1 ∧
      (∀ y : HermitianStrip ρ r, ‖laplace a y.z‖ ≤ 1) ∧
      ∃ P : Operators D, (∀ t, ScalarLaw P t (fun π => laplace a (Z.z (label c π)))) ∧
        ∀ t, (∀ n, L.Estimated t (transform L P n f)) →
          Tendsto (fun n => discreteAt D L t (transform L P n f)) atTop
            (𝓝 (slice c L t (input L f) ω)) := by
  obtain ⟨N, hN, a, ha, hone, hle, hlt⟩ := (Z.point ω r hω).peak
  obtain ⟨P, hs⟩ := hlocal N hN a ha
  refine ⟨N, hN, a, ha, hone, hle, P, hs, fun t he => ?_⟩
  refine slice_limit c L t P (fun κ => laplace a (Z.z κ)) f he (hs t) ω hone ?_
  intro κ hne hk
  exact hlt (Z.point κ r (hb t κ hk)) fun h => hne (Z.eq_of_orbit h)

omit [Fintype W] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A finite truncation containing the target radius gives the same
limit, since the other radii do not contain this parameter. -/
theorem finite_radii_limit (P : Operators D) (ω : Ω)
    (height : Ω → ℝ) (hc : ∀ i ν, height (c i ν) =
      infinitesimalRadius F (G.component i).G (D.component i).data.induction.hsmooth
        (D.component i).data.frame ν)
    (S : Finset ℝ) (hS : height ω ∈ S)
    (he : ∀ t ∈ S, L.Estimated t (input L f))
    (hlim : ∀ t ∈ S, Tendsto (fun n => discreteAt D L t (transform L P n f)) atTop
      (𝓝 (slice c L t (input L f) ω))) :
    Tendsto (fun n => ∑ t ∈ S, discreteAt D L t (transform L P n f)) atTop
      (𝓝 (slice c L (height ω) (input L f) ω)) := by
  have h := tendsto_finsetSum S hlim
  rw [Finset.sum_eq_single_of_mem _ hS (fun t ht hne =>
    slice_eq_zero_of_radius c L t _ (he t ht) height hc ω (Ne.symm hne))] at h
  exact h

end Langlands.Stabilization.Ordinary.Spectral.DiscretePowers
