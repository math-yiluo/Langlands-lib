import Langlands.Stabilization.Descent.PGL2Levels
import Langlands.Galois.Local.AbsoluteProof

/-! # Good reduction at the odd primes for the projective involution -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableCorrespondence Input.Parameters
open scoped NumberField

namespace PGL2Involution

private lemma enlarge (bad : Finset (Place ℚ)) (N : ℕ) :
    ∃ (V : Finset (Place ℚ)) (S : Finset Primes),
      bad ⊆ V ∧ Covers V S ∧ ∀ p : Primes, p.val ≤ max 5 (N + 1) → p ∈ S := by
  classical
  let small := (Finset.Iic (max 5 (N + 1))).preimage (fun p : Primes => p.val)
    Subtype.val_injective.injOn
  let T := bad.toRight ∪ small.image primeOf.symm
  refine ⟨Finset.univ.disjSum T, T.image primeOf, ?_,
    ⟨fun _ => Finset.inl_mem_disjSum.mpr (Finset.mem_univ _), ?_⟩, ?_⟩
  · rintro (w | v) h
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
    · exact Finset.inr_mem_disjSum.mpr (Finset.mem_union_left _ (Finset.mem_toRight.mpr h))
  · intro v
    simp only [Finset.inr_mem_disjSum, Finset.mem_image, Equiv.apply_eq_iff_eq, exists_eq_right]
  · intro p hp
    have h : p ∈ small := Finset.mem_preimage.mpr (Finset.mem_Iic.mpr hp)
    exact Finset.mem_image.mpr ⟨primeOf.symm p,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), primeOf.apply_symm_apply p⟩

private lemma integral_M (p : Primes) : integralAt p (M (FieldAt p)) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [M, Covering.BrylinskiDeligne.PGL2ScalarGraph.swapMatrix]

private lemma two_unit (v : FinitePlace ℚ) (hv : (primeOf v).val ≠ 2) : LocalUnit v 2 := by
  have hn : (2 : 𝓞 ℚ) ∉ v.asIdeal := by
    intro h
    have hd : (primeOf v).val ∣ 2 := by
      apply (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mpr
      simpa only [Nat.cast_ofNat, map_ofNat] using
        (Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))).mpr h
    exact hv ((Nat.prime_dvd_prime_iff_eq (primeOf v).property Nat.prime_two).mp hd)
  have hval : Valued.v (2 : FiniteCompletion ℚ v) = 1 := by
    have h := v.valuedAdicCompletion_eq_valuation (K := ℚ) (2 : 𝓞 ℚ)
    rw [(v.valuation_eq_one_iff_notMem (K := ℚ)).mpr hn] at h
    simpa only [map_ofNat] using h
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let K := FiniteCompletion ℚ v
  -- The valuative relation on the completion comes from its adic valuation.
  have he : (ValuativeRel.valuation K).IsEquiv (Valued.v (R := FiniteCompletion ℚ v)) :=
    fun _ _ => ((ValuativeRel.valuation K).vle_iff_le).symm
  have hbase : ValuativeRel.valuation K 2 = 1 := he.eq_one_iff_eq_one.mpr hval
  have h := (Valuation.HasExtension.val_map_eq_one_iff (ValuativeRel.valuation K)
    (LocalGalois.localClosureValuation K) 2).mpr hbase
  rw [map_ofNat] at h
  exact h

open LocalGalois IsLocalRing in
private lemma inertia_fixes (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (h₂ : localClosureValuation K 2 = 1)
    (i : AlgebraicClosure K) (hi : i ^ 2 = -1) (σ : Field.absoluteGaloisGroup K)
    (hσ : σ ∈ absoluteInertia K) :
    (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ) i = i := by
  let τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ
  have hs : (τ i) ^ 2 = i ^ 2 := by rw [← map_pow, hi, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  let w := localClosureValuation K
  have hu : w i = 1 := by
    apply (pow_eq_one_iff_of_nonneg (show 0 ≤ w i from zero_le) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← map_pow, hi, Valuation.map_neg, map_one]
  let x : closureIntegers K := ⟨i, hu.le⟩
  -- Inertia forces the difference into the maximal ideal.
  have hr := (absoluteInertia_mem K σ).mp hσ x
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at hr
  have hlt := (w.mem_maximalIdeal_iff).mp hr
  change w (τ i - i) < 1 at hlt
  rw [h, show -i - i = -(2 * i) by ring, Valuation.map_neg, map_mul, hu, mul_one] at hlt
  exact (hlt.ne h₂).elim

private lemma good_ratio {v : FinitePlace ℚ} (hv : (primeOf v).val ≠ 2)
    (z : LocalBar v) (hz : EigenRatio v z) : z = -1 ∧ ∀ b, GoodRoot v z b := by
  obtain ⟨a, c, hsum, hprod, rfl⟩ := hz
  have hc : c ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have h : a / c = -1 := by rw [eq_neg_of_add_eq_zero_left hsum, neg_div, div_self hc]
  refine ⟨h, fun b => ?_⟩
  rw [h]
  refine ⟨?_, fun _ => ?_, fun _ hne => (hne rfl).elim⟩
  · unfold LocalUnit
    rw [Valuation.map_neg, map_one]
  · rw [show (-1 : LocalBar v) - 1 = -2 by ring]
    unfold LocalUnit
    rw [Valuation.map_neg]
    exact two_unit v hv

end PGL2Involution

open PGL2Involution

theorem pgl2Levels : PGL2LevelsStatement := by
  refine ⟨enlarge, integral_M, ?_, ?_⟩
  · intro v hv
    let := FiniteCompletion.valuativeRel v
    let := FiniteCompletion.isNonarchimedeanLocalField v
    exact ⟨inertia_fixes (FiniteCompletion ℚ v) (two_unit v hv), good_ratio hv⟩
  · intro V A P R x S hc h₂ hstd
    constructor
    · intro v hv z b hz
      have hodd : (primeOf v).val ≠ 2 := by
        intro he
        have hp : primeOf v = ⟨2, Nat.prime_two⟩ := Subtype.ext he
        exact hv ((hc.2 v).mpr (hp.symm ▸ h₂))
      exact (good_ratio hodd z ((hstd v hv).1 z b hz)).2 b
    · intro v hv
      obtain ⟨j, a, hj, ha, hchi⟩ := (hstd v hv).2
      refine ⟨a, ?_, hchi⟩
      rw [← ha]
      exact hj _ (integral_M (primeOf v))

end Langlands.Stabilization.Descent
