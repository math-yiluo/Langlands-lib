import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralOfParametricStatement

/-! # The constant-family case of compact Cartan regularity -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Langlands.QuotientIntegration
open scoped ContDiff ENNReal NNReal Topology

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open RealReductiveGroup

universe u v

open private schwartzDerivativeSeminorm_zero from Langlands.Representation.RealReductive.Schwartz

/-- The compact Cartan regularity theorem for an individual Schwartz function follows by
specializing its parametric form to the one-point real normed space. -/
theorem compactCartanInvariantIntegralOfParametric :
    CompactCartanInvariantIntegralOfParametricStatement.{u, v} := by
  intro hparam 𝔸 _ _ _ _ _ G _ _ _ R hR 𝔥 h𝔥 P hP d μ _ μH _ _ ν hν
  obtain ⟨hregular, hbounds, hextend⟩ := hparam 𝔸 G R hR 𝔥 h𝔥 P hP d μ μH ν hν
  let V := PUnit.{u + 1}
  let : NormedSpace ℝ V := ⟨fun r _ => by
    change (0 : ℝ) ≤ ‖r‖ * 0
    rw [mul_zero]⟩
  let : FiniteDimensional ℝ V := Module.Finite.of_finite
  let a : V := PUnit.unit
  have const_deriv (f : R.zeroGroup → ℂ) (k : ℕ) (w : Fin k → V) (b : V) :
      (fun g => iteratedFDeriv ℝ k (fun _ : V => f g) b w) = if k = 0 then f else 0 := by
    by_cases hk : k = 0
    · subst k
      simp [iteratedFDeriv_zero_apply]
    · simp only [hk, ite_false, iteratedFDeriv_const_of_ne hk, Pi.zero_apply]
      rfl
  have family_smooth (f : R.zeroGroup → ℂ) (hf : R.schwartzSpace d f)
      (g : R.zeroGroup) (b : V) :
      ContDiffAt ℝ ∞ (fun p : R.zeroGroupLieAlgebra × V => f (g * R.zeroGroupExp p.1))
        (0, b) :=
    (hf.1 g).comp (f := Prod.fst) (0, b) contDiffAt_fst
  have family_schwartz (f : R.zeroGroup → ℂ) (hf : R.schwartzSpace d f)
      (k : ℕ) (w : Fin k → V) (b : V) :
      R.schwartzSpace d (fun g => iteratedFDeriv ℝ k (fun _ : V => f g) b w) := by
    rw [const_deriv]
    split
    · exact hf
    · exact (schwartzSubmodule d).zero_mem
  have family_bounds (f : R.zeroGroup → ℂ) (hf : R.schwartzSpace d f)
      (k : ℕ) (w : Fin k → V) (left right : List R.zeroGroupLieAlgebra) (s : ℝ) (b₀ : V) :
      ∃ C : ℝ≥0, ∀ᶠ b in 𝓝 b₀,
        schwartzDerivativeSeminorm d left right s
          (fun g => iteratedFDeriv ℝ k (fun _ : V => f g) b w) ≤ C := by
    have hfinite : schwartzDerivativeSeminorm d left right s f < ⊤ := by
      refine lt_of_le_of_lt ?_ (hf.2 left right (max s 0) (le_max_right ..))
      exact HarishChandraSchwartz.nu_mono (fun g : R.zeroGroup => R.cartanLength_nonneg (g : G))
        (le_max_left ..) _
    refine ⟨(schwartzDerivativeSeminorm d left right s f).toNNReal,
      Filter.Eventually.of_forall fun b => ?_⟩
    rw [const_deriv, ENNReal.coe_toNNReal hfinite.ne]
    split
    · exact le_rfl
    · rw [schwartzDerivativeSeminorm_zero]
      exact zero_le
  have integral_zero (x : R.rhoCover 𝔥 P) : R.invariantIntegral 𝔥 P ν 0 x = 0 := by
    classical
    unfold invariantIntegral cartanOrbitalIntegral
    have hzero : ∀ q, centralizingOrbitFunction (R.cartanSubgroup 𝔥)
        ((x.val.1 : R.cartanSubgroup 𝔥) : R.zeroGroup) 0 q = 0 := by
      intro q
      by_cases hc : R.cartanSubgroup 𝔥 ≤
          Subgroup.centralizer {((x.val.1 : R.cartanSubgroup 𝔥) : R.zeroGroup)}
      · induction q using Quotient.inductionOn with
        | _ g => rw [centralizingOrbitFunction_mk hc]; rfl
      · simp [centralizingOrbitFunction, hc]
    simp only [hzero, MeasureTheory.integral_zero, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨E, hE, hderiv⟩ := hregular V (fun _ => f) (family_smooth f hf)
      (family_schwartz f hf) (family_bounds f hf)
    refine ⟨fun x => E x a, fun x hx => ?_, fun x hx => ?_⟩
    · exact (hE x hx a).comp (f := fun Y => (Y, a)) 0
        (contDiffAt_id.prodMk contDiffAt_const)
    · simpa only [iteratedFDeriv_zero_apply] using hderiv x hx 0 Fin.elim0 a
  · intro word r hr
    obtain ⟨C, n, left, right, s, hC⟩ := hbounds word r hr
    refine ⟨C, n, left, right, s, fun f hf E hE hagree => ?_⟩
    have h := hC V (fun _ => f) (family_smooth f hf) (family_schwartz f hf)
      (family_bounds f hf) (fun x _ => E x)
      (fun x hx b => (hE x hx).comp (0, b) contDiffAt_fst) ?_ 0 Fin.elim0 a
    · simpa only [iteratedFDeriv_zero_apply] using h
    · intro x hx k w b
      by_cases hk : k = 0
      · subst k
        simpa only [iteratedFDeriv_zero_apply] using hagree x hx
      · simp only [iteratedFDeriv_const_of_ne hk, Pi.zero_apply]
        exact (integral_zero x).symm
  · intro f hf
    obtain ⟨E, hE, hderiv⟩ := hextend V (fun _ => f) (family_smooth f hf)
      (family_schwartz f hf) (family_bounds f hf)
    refine ⟨fun x => E x a, fun x hx => ?_, fun x hx => ?_⟩
    · exact (hE x hx a).comp (f := fun Y => (Y, a)) 0
        (contDiffAt_id.prodMk contDiffAt_const)
    · simpa only [iteratedFDeriv_zero_apply] using hderiv x hx 0 Fin.elim0 a

end Langlands.RealReductive

end
