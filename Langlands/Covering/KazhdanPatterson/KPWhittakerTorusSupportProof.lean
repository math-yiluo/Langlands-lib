import Langlands.Covering.KazhdanPatterson.KPWhittakerTorusSupportStatement
import Langlands.Covering.KazhdanPatterson.KPWhittakerRankOneCell
import Langlands.AllField.HarmonicAnalysis.SchwartzBruhatValuationBoundsProof
import Langlands.LocalField.LocalFieldArithmetic

/-!
# Support of Whittaker coefficients on the covered torus: proof

An open subgroup fixing the smooth vector contains the lifted simple-root elements
with parameter in a small normalized ball. Conjugating such an element by a lift of a
diagonal matrix multiplies its parameter by the simple-root value, so for a large
simple-root value the conjugate is a lifted simple-root element with a fixed parameter
`a` at which the additive character is nontrivial. The Whittaker equivariance then
multiplies the coefficient by `ψ(a) ≠ 1`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

/-- The support bound of Kazhdan–Patterson I.4.1(a): a Whittaker coefficient of a smooth
vector vanishes on the covered torus once some simple-root value exceeds a common bound. -/
theorem kpWhittakerTorusSupport : KPWhittakerTorusSupportStatement.{u, v} := by
  intro F _ _ _ _ r n _ σ D hn V _ _ ρ x hx ψ ℓ hℓ
  let : TopologicalSpace σ.Extension := D.topology
  let T := LocalFieldData.ofInstances F
  obtain ⟨K, hK⟩ := hx
  have hfix : ∀ g ∈ K, ρ g x = x := fun g hg =>
    (Representation.mem_invariants _ x).mp hK ⟨g, hg⟩
  -- The parameters of the lifted simple-root elements lying in `K`.
  let S : Set F := ⋂ i : Fin r, {a : F | (kpWhittakerSimpleRoot σ D hn i a : σ.Extension) ∈ K}
  have hS : S ∈ 𝓝 (0 : F) := by
    refine Filter.iInter_mem.mpr fun i => ?_
    have hcont : Continuous fun a : F => (kpWhittakerSimpleRoot σ D hn i a : σ.Extension) :=
      continuous_subtype_val.comp (continuous_kpWhittakerSimpleRoot σ D hn i)
    have h0 : (kpWhittakerSimpleRoot σ D hn i 0 : σ.Extension) = 1 := by
      have h := kpWhittakerSimpleRoot_add σ D hn i 0 0
      rw [add_zero] at h
      rw [mul_eq_left.mp h.symm]
      rfl
    refine (K.isOpen.preimage hcont).mem_nhds ?_
    change (kpWhittakerSimpleRoot σ D hn i 0 : σ.Extension) ∈ K
    rw [h0]
    exact K.one_mem
  obtain ⟨ε, hε, hball⟩ := T.exists_normalizedAbs_ball_subset (s := S) hS
  -- A parameter at which the additive character is nontrivial.
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp ψ.nontrivial
  have ha' : ψ.complex a ≠ 1 := by
    rw [HarmonicAnalysis.UnitaryAdditiveCharacter.complex_apply]
    exact fun h => ha (Circle.coe_eq_one.mp h)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (AddChar.map_zero_eq_one _)
  have hapos : 0 < T.normalizedAbs a := T.normalizedAbs_pos ha0
  refine ⟨T.normalizedAbs a / ε, div_pos hapos hε, ?_⟩
  rintro h t hht ⟨i, hi⟩
  have htc : (t i.castSucc : F) ≠ 0 := (t i.castSucc).ne_zero
  have hts : (t i.succ : F) ≠ 0 := (t i.succ).ne_zero
  set b : F := (t i.castSucc : F) / (t i.succ : F) with hb_def
  -- The parameter whose conjugate by `h` is `a`.
  set y : F := a * (t i.succ : F) / (t i.castSucc : F) with hy_def
  have hyb : y * b = a := by
    rw [hy_def, hb_def]
    field_simp
  have hy : T.normalizedAbs y < ε := by
    have h1 : T.normalizedAbs a < T.normalizedAbs b * ε := (div_lt_iff₀ hε).mp hi
    have h2 : T.normalizedAbs y * T.normalizedAbs b < ε * T.normalizedAbs b := by
      rw [← T.normalizedAbs_mul, hyb, mul_comm ε]
      exact h1
    exact lt_of_mul_lt_mul_right h2 (T.normalizedAbs_nonneg b)
  have hyK : (kpWhittakerSimpleRoot σ D hn i y : σ.Extension) ∈ K :=
    Set.mem_iInter.mp (hball y hy) i
  have hconj : h * (kpWhittakerSimpleRoot σ D hn i y : σ.Extension) * h⁻¹ =
      (kpWhittakerSimpleRoot σ D hn i a : σ.Extension) := by
    rw [kpWhittakerSimpleRoot_coe, kpWhittakerSimpleRoot_coe,
      conj_kpTransvectionPowerLift_of_diagonal σ hht (simpleSwap_castSucc_ne_succ i) y]
    congr 1
    rw [Units.val_inv_eq_inv_val, hy_def]
    field_simp
  have hmove : h * (kpWhittakerSimpleRoot σ D hn i y : σ.Extension) =
      (kpWhittakerSimpleRoot σ D hn i a : σ.Extension) * h := by
    rw [← hconj, inv_mul_cancel_right]
  have hW : ℓ (ρ h x) = ψ.complex a * ℓ (ρ h x) := by
    calc ℓ (ρ h x)
        = ℓ (ρ h (ρ (kpWhittakerSimpleRoot σ D hn i y : σ.Extension) x)) := by
          rw [hfix _ hyK]
      _ = ℓ (ρ (kpWhittakerSimpleRoot σ D hn i a : σ.Extension) (ρ h x)) := by
          rw [← Module.End.mul_apply, ← map_mul, hmove, map_mul, Module.End.mul_apply]
      _ = ψ.complex a * ℓ (ρ h x) := by
          rw [(mem_kpWhittakerFunctionals σ D hn ψ ρ ℓ).mp hℓ, kpWhittakerCharacter_simpleRoot]
  have hsub : (1 - ψ.complex a) * ℓ (ρ h x) = 0 := by
    rw [sub_mul, one_mul, ← hW, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm ha'))

end Langlands.KazhdanPatterson
