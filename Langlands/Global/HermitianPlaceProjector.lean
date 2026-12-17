import Langlands.Global.IntegralFiniteAdelePadicProduct
import Langlands.Shimura.Unitary.HarrisProPLevels
import Langlands.Shimura.Unitary.Adelic

/-! # Contracting the coordinates in a finite set of rational places -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Filter Topology NumberField
open scoped Classical

namespace Langlands.Global.WeilSiegel

local notation "V" => Langlands.Global.FinitePlace ℚ
local notation "Af" => FiniteAdeles ℚ

variable (S : Finset V)

/-- The product of the rational primes at the selected places. -/
def framePlaceModulus : ℕ := ∏ v ∈ S, Rat.HeightOneSpectrum.natGenerator v

theorem framePlaceModulus_pos : 0 < framePlaceModulus S :=
  Finset.prod_pos fun v _ => (Rat.HeightOneSpectrum.prime_natGenerator v).pos

/-- The idempotent of the finite adeles which selects the given coordinates. -/
def framePlaceProjector : Af :=
  integralFiniteAdelesProductEquiv ℚ (fun v => if v ∈ S then 1 else 0)

theorem framePlaceProjector_integral : framePlaceProjector S ∈ integralFiniteAdeles ℚ :=
  (integralFiniteAdelesProductEquiv ℚ (fun v => if v ∈ S then 1 else 0)).property

theorem framePlaceProjector_eval (v : V) :
    finiteEvaluation v (framePlaceProjector S) = if v ∈ S then 1 else 0 := by
  change ((if v ∈ S then 1 else 0 : v.adicCompletionIntegers ℚ) : FiniteCompletion ℚ v) = _
  split <;> rfl

theorem framePlaceProjector_idem : framePlaceProjector S * framePlaceProjector S =
    framePlaceProjector S := by
  apply RestrictedProduct.ext
  intro v
  change finiteEvaluation v (framePlaceProjector S * framePlaceProjector S) = finiteEvaluation v (framePlaceProjector S)
  rw [_root_.map_mul,framePlaceProjector_eval]
  split <;> simp

private theorem tendsto_projected_power_local (N : ℕ) (hN : framePlaceModulus S ∣ N) (v : V) :
    Tendsto (fun n : ℕ => finiteEvaluation v (framePlaceProjector S * (N : Af)^n))
      atTop (𝓝 0) := by
  simp only [_root_.map_mul,map_pow,map_natCast,framePlaceProjector_eval]
  by_cases hv : v ∈ S
  · simp only [ite_eq_left hv, one_mul]
    let : NontriviallyNormedField (FiniteCompletion ℚ v) := completionNormedField v
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    apply norm_natCast_adicCompletion_lt_one v
    apply (Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))).mp
    rw [map_natCast]
    apply (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mp
    exact (Finset.dvd_prod_of_mem Rat.HeightOneSpectrum.natGenerator hv).trans hN
  · simp only [ite_eq_right hv,zero_mul]
    exact tendsto_const_nhds

/-- Integral coordinates let the product topology control the restricted product
limit. Multiples of the modulus give the same contraction. -/
theorem tendsto_framePlaceProjector_pow {N : ℕ} (hN : framePlaceModulus S ∣ N) :
    Tendsto (fun n : ℕ => framePlaceProjector S * (N : Af)^n) atTop (𝓝 0) := by
  let F := integralFiniteAdelesProductEquiv ℚ
  let f : ℕ → integralFiniteAdeles ℚ := fun n =>
    ⟨framePlaceProjector S * (N : Af)^n, (integralFiniteAdeles ℚ).mul_mem
      (framePlaceProjector_integral S) ((integralFiniteAdeles ℚ).pow_mem
        (natCast_mem (integralFiniteAdeles ℚ) N) n)⟩
  have ht : Tendsto (fun n => F.symm (f n)) atTop (𝓝 (F.symm 0)) := by
    apply tendsto_pi_nhds.mpr
    intro v
    apply tendsto_subtype_rng.mpr
    exact tendsto_projected_power_local S N hN v
  have hf : Tendsto f atTop (𝓝 0) := by
    have hF : Continuous F := continuous_integralFiniteAdelesProductEquiv ℚ
    simpa only [Function.comp_def,RingEquiv.apply_symm_apply] using
      (hF.tendsto (F.symm 0)).comp ht
  exact (continuous_subtype_val.tendsto (0 : integralFiniteAdeles ℚ)).comp hf

end Langlands.Global.WeilSiegel
