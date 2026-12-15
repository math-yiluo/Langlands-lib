import Langlands.Covering.KazhdanPatterson.KPCoveredCellProjection
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Interpolation of cell projections on finite exponent sets -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open BaseChange
open scoped Classical

variable {r : ℕ}

/-- A single finite combination of strict evaluations producing normalized
multiplicity on all multisets with exponents in a given set. -/
def IsKPCellInterpolation (s : Set (Fin r → ℂˣ)) (z : Fin r → ℂˣ)
    (a : StrictWeight r →₀ ℂ) : Prop :=
  ∀ m : Multiset (Fin r → ℂˣ), (∀ x ∈ m, x ∈ s) →
    ∑ w ∈ a.support, a w * kpCellCharacterSum m w = kpCellProjection z m

theorem exists_kpCellInterpolation {s : Set (Fin r → ℂˣ)} (hs : s.Finite) (z : Fin r → ℂˣ) :
    ∃ a, IsKPCellInterpolation s z a := by
  let S := tupleWeightCharacter '' s
  let P := Finsupp.supported ℂ ℂ S
  have : FiniteDimensional ℂ P := by
    unfold P
    rw [Finsupp.supported_eq_span_single]
    exact Module.Finite.span_of_finite ℂ ((hs.image _).image _)
  let ev : StrictWeight r → P →ₗ[ℂ] ℂ := fun w =>
    (LinearMap.proj w).comp ((strictWeightCharacterEvaluation r).comp P.subtype)
  let L : P →ₗ[ℂ] ℂ := (kpWeylCount z : ℂ)⁻¹ • (Finsupp.lapply (tupleWeightCharacter z)).comp P.subtype
  have hker : ⨅ w, LinearMap.ker (ev w) ≤ LinearMap.ker L := by
    intro p hp
    have hp0 : p.val = 0 := by
      apply strictWeightCharacterCoefficients_eq (fun _ => 1) (fun _ => one_ne_zero)
      intro w
      rw [map_zero, Pi.zero_apply, one_mul, one_mul]
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hp w)
    rw [show p = 0 from Subtype.ext hp0]
    exact Submodule.zero_mem _
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker hker)
  refine ⟨a, fun m hm => ?_⟩
  have hm' : (jacquetWeightMultiplicities 1 m).coefficients ∈ P := by
    apply (Finsupp.mem_supported ℂ _).mpr
    intro χ hχ
    have hn := Finsupp.mem_support_iff.mp hχ
    simp only [JacquetWeightMultiplicities.coefficients, Finsupp.mapRange_apply,
      jacquetWeightMultiplicities, pow_one, Multiset.toFinsupp_apply, Nat.cast_ne_zero] at hn
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.count_ne_zero.mp hn)
    exact ⟨x, hm x hx, rfl⟩
  let p : P := ⟨_, hm'⟩
  have hev (w) : ev w p = kpCellCharacterSum m w := by
    change strictWeightCharacterEvaluation r (jacquetWeightMultiplicities 1 m).coefficients w = _
    rw [strictWeightCharacterEvaluation_jacquetWeightMultiplicities, one_smul]
    rfl
  have hL : L p = kpCellProjection z m := by
    change (kpWeylCount z : ℂ)⁻¹ * (jacquetWeightMultiplicities 1 m).coefficients (tupleWeightCharacter z) = _
    simp only [kpCellProjection, div_eq_inv_mul, JacquetWeightMultiplicities.coefficients,
      Finsupp.mapRange_apply, jacquetWeightMultiplicities, pow_one, Multiset.toFinsupp_apply,
      Multiset.count_map_eq_count' _ _ tupleWeightCharacter_injective]
  rw [← hL, ← ha]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hev]

end Langlands.KazhdanPatterson
