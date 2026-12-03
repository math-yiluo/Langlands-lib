import Langlands.Shimura.PEL.HarrisTaylorCMCentralRestoration
import Langlands.Shimura.Unitary.HarrisCentralPairCompatibility
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! # Module and unitarity properties of the Harris central twists -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}
  {V : Type} [AddCommGroup V] [Module ℂ V]

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "Gℝ" => HarrisRealGroup n I d
local notation "K∞" => harrisKInfinity n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔤" => HarrisLieAlgebra n I
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "P" => harrisPair n I d
local notation "Pc" => harrisUnitaryStabilizerPair n I d
local notation "pK" => harrisKInfinityUnitaryProjection n I d
local notation "pL" => harrisUnitaryLieProjection n I
local notation "R" => harrisAbsMultiplierRoot n I d

/-- The central compact twist acts by the inverse integral power of the positive root. -/
theorem harrisCentralTwistCompact_apply (hn : 0 < n) (m : ℤ)
    (πK : Representation ℂ Kc V) (k : K∞) (v : V) :
    harrisCentralTwistCompact hn m πK k v = (((R k.val : ℝ) ^ (-m) : ℝ) : ℂ) • πK (pK hn k) v := by
  change (((R k.val ^ (-m) : ℝˣ) : ℝ) : ℂ) • πK (pK hn k) v = _
  rw [Units.val_zpow_eq_zpow_val]

omit [DecidableEq I] in
/-- The central Lie twist subtracts the multiplier differential times half the weight. -/
theorem harrisCentralTwistLie_apply (m : ℤ) (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ V) (x : 𝔤) (v : V) :
    harrisCentralTwistLie m π x v = π (pL x) v + (-(m : ℂ) * (x.factor / 2)) • v := rfl

private theorem harrisRoot_continuous : Continuous (R : Gℝ → ℝˣ) := by
  have hν : Continuous (fun g : Gℝ => ((σ).multiplier g : ℝ)) :=
    Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)
  have hval : Continuous (fun g : Gℝ => (R g : ℝ)) := hν.abs.sqrt
  apply Units.continuous_iff.mpr
  refine ⟨hval, ?_⟩
  simp only [Units.val_inv_eq_inv_val]
  exact hval.inv₀ fun g => Units.ne_zero (R g)

private theorem harrisKInfinityUnitaryProjection_continuous (hn : 0 < n) :
    Continuous (pK hn : K∞ → Kc) := by
  have hA : Continuous ((σ).underlyingUnit : Gℝ → Mˣ) :=
    continuous_fst.comp continuous_subtype_val
  have hSc : Continuous (AlgebraInvolution.scalarUnits : ℝˣ → Mˣ) :=
    (continuous_algebraMap ℝ M).units_map _
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  change Continuous (fun k : K∞ => (σ).underlyingUnit ((σ).unitaryInclusion (pK hn k).val))
  simp_rw [harrisKInfinityUnitaryProjection_inclusion, map_mul, map_inv]
  exact (hSc.comp (harrisRoot_continuous.comp continuous_subtype_val)).inv.mul
    (hA.comp continuous_subtype_val)

/-- The actual central extension preserves the Harish-Chandra module conditions. -/
theorem harrisCentralTwist_isGKModule [Fintype I] (hn : 0 < n) (m : ℤ)
    {πK : Representation ℂ Kc V} {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : (Pc).IsGKModule πK π) :
    (P).IsGKModule (harrisCentralTwistCompact hn m πK) (harrisCentralTwistLie m π) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    have hle : FiniteVectors.orbitSpan (harrisCentralTwistCompact hn m πK) v ≤
        FiniteVectors.orbitSpan πK v := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      show harrisCentralTwistCompact hn m πK k v ∈ FiniteVectors.orbitSpan πK v
      rw [harrisCentralTwistCompact_apply]
      exact Submodule.smul_mem _ _ (FiniteVectors.action_mem_orbitSpan πK (pK hn k) v)
    have : Module.Finite ℂ (FiniteVectors.orbitSpan πK v) := h.1 v
    exact Submodule.finiteDimensional_of_le hle
  · intro v ℓ
    have hval : Continuous (fun k : K∞ => ((R k.val ^ (-m) : ℝˣ) : ℝ)) :=
      Units.continuous_val.comp
        ((harrisRoot_continuous.comp
          (continuous_subtype_val : Continuous ((↑) : K∞ → Gℝ))).zpow (-m))
    have hc : Continuous (fun k : K∞ => (((R k.val : ℝ) ^ (-m) : ℝ) : ℂ)) := by
      apply Complex.continuous_ofReal.comp
      simpa only [Units.val_zpow_eq_zpow_val] using hval
    refine (hc.mul ((h.2.1 v ℓ).comp (harrisKInfinityUnitaryProjection_continuous hn))).congr ?_
    intro k
    simp only [harrisCentralTwistCompact_apply, map_smul, smul_eq_mul, Pi.mul_apply,
      Function.comp_apply]
  · intro γ x hx v ℓ
    let r : ℝ → ℝ := fun t => (R (γ t).val : ℝ)
    have h0 := harrisPair_isCompatible.tangent_zero γ x hx
    have hr0 : r 0 = 1 := by simp [r, h0]
    have hr := harrisRoot_hasDerivAt hn hx
    have hd := ((hasDerivAt_zpow (-m) (r 0) (Or.inl (by rw [hr0]; exact one_ne_zero))).comp
      (0 : ℝ) hr).ofReal_comp
    have hxr := harrisPair_isCompatible.tangent_mem_realForm γ x hx
    have hxreal : (x.factor.re : ℂ) = x.factor := by
      apply Complex.ext <;> simp [hxr.1]
    have hd' : HasDerivAt (fun t => ((r t ^ (-m) : ℝ) : ℂ))
        (-(m : ℂ) * (x.factor / 2)) 0 := by
      simpa only [Function.comp_def, hr0, one_zpow, mul_one, Int.cast_neg, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_intCast, Complex.ofReal_div, Complex.ofReal_ofNat,
        hxreal] using hd
    have ht := h.2.2.1 _ _ (harrisUnitaryTangent_projection hn hx) v ℓ
    have hm := hd'.mul ht
    have h₁ : ℓ (πK (pK hn (γ 0)) v) = ℓ v := by rw [h0, map_one, map_one, Module.End.one_apply]
    have h₂ : ((r 0 ^ (-m) : ℝ) : ℂ) = 1 := by rw [hr0, one_zpow, Complex.ofReal_one]
    simp only [h₁, h₂, one_mul] at hm
    simp only [harrisCentralTwistCompact_apply, harrisCentralTwistLie_apply, map_add, map_smul,
      smul_eq_mul]
    exact hm.congr_deriv (add_comm _ _)
  · intro k x v
    have hf : ((P).ad k x).factor = x.factor := harrisAd_factor k.val x
    simp only [harrisCentralTwistCompact_apply, harrisCentralTwistLie_apply,
      harrisUnitaryLieProjection_ad hn k, hf, map_add, map_smul, smul_add]
    rw [h.2.2.2, smul_comm]

/-- The unitary form of the norm-one module has similitude exponent `-m` after extension. -/
theorem harrisCentralTwist_isEssentiallyUnitarizable (hn : 0 < n) (m : ℤ)
    {πK : Representation ℂ Kc V} {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : (Pc).IsUnitarizable πK π) :
    IsHarrisEssentiallyUnitarizable (harrisCentralTwistCompact hn m πK) (harrisCentralTwistLie m π) := by
  obtain ⟨b, hb⟩ := h
  let c := b.toInnerProductCore
  refine ⟨(-m : ℤ), c, ?_, ?_⟩
  · intro k v w
    let r : ℝ := (R k.val : ℝ)
    let a : ℝ := r ^ (-m)
    have hr : r ^ 2 = ((σ).multiplier k.val : ℝ) :=
      congrArg (fun u : ℝˣ => (u : ℝ)) (harrisAbsMultiplierRoot_sq n I d hn k)
    have ha : a * a = |((σ).multiplier k.val : ℝ)| ^ ((-m : ℤ) : ℝ) := by
      rw [abs_of_pos (harrisKInfinity_multiplier_pos n I d hn k), Real.rpow_intCast, ← hr]
      simp only [a, pow_two, mul_zpow]
    simp only [harrisCentralTwistCompact_apply]
    change c.inner ((a : ℂ) • πK (pK hn k) v) ((a : ℂ) • πK (pK hn k) w) = _
    rw [c.smul_left, InnerProductSpace.Core.inner_smul_right, Complex.conj_ofReal, b.invariant,
      ← mul_assoc, ← Complex.ofReal_mul, ha]
  · intro x hx v w
    let s : ℝ := -(m : ℝ) * (x.factor.re / 2)
    have hc : (x.factor.re : ℂ) = x.factor := by apply Complex.ext <;> simp [hx.1]
    have hs : -(m : ℂ) * (x.factor / 2) = (s : ℂ) := by rw [← hc]; simp [s]
    have hh := hb (pL x) (harrisUnitaryLieProjection_mem_realForm hx) v w
    change c.inner (π (pL x) v) w + c.inner v (π (pL x) w) = 0 at hh
    simp only [harrisCentralTwistLie_apply, hs, c.add_left, InnerProductSpace.Core.inner_add_right,
      c.smul_left, InnerProductSpace.Core.inner_smul_right, Complex.conj_ofReal]
    change (c.inner (π (pL x) v) w + (s : ℂ) * c.inner v w) +
      (c.inner v (π (pL x) w) + (s : ℂ) * c.inner v w) = _
    calc
      _ = (c.inner (π (pL x) v) w + c.inner v (π (pL x) w)) +
          ((s : ℂ) + (s : ℂ)) * c.inner v w := by ring
      _ = _ := by
        rw [hh, zero_add]
        push_cast
        simp only [s, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
          Complex.ofReal_intCast, Complex.ofReal_ofNat]
        ring

end Langlands.Shimura
