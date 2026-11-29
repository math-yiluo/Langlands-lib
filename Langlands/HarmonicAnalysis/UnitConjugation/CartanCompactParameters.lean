import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof

/-! # Compact bounds on the parameters of a fixed Cartan -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open ConjugationDomain Polynomial Set

/-- A compact ambient set meets conjugates of points of a commutative reduced
subalgebra only for parameters in a fixed compact subset of that subalgebra. -/
theorem exists_compact_cartanParameters
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : Type*} [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
    (C : Subalgebra F A) (hcomm : ∀ a b : C, a * b = b * a) [IsReduced C]
    (S : Set A) (hS : IsCompact S) :
    ∃ K : Set C, IsCompact K ∧
      ∀ (y : C) (g : Aˣ), conjugationHomeomorph g (y : A) ∈ S → y ∈ K := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : CommRing C := { (inferInstance : Ring C) with mul_comm := hcomm }
  let : IsArtinianRing C := IsArtinianRing.of_finite F C
  let : IsSemisimpleRing C := IsArtinianRing.isSemisimpleRing_of_isReduced C
  let : IsModuleTopology F C := isModuleTopology_submodule C.toSubmodule
  let : IsTopologicalRing C := IsModuleTopology.isTopologicalRing F C
  let : ContinuousSMul F C := IsModuleTopology.toContinuousSMul F C
  obtain ⟨K, hK, hroot⟩ := exists_isCompact_conj_of_integral F C
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
    (continuous_charpolyCoefficients (F := F) (A := A)).continuousOn
  obtain ⟨t, ht0, ht⟩ := NormedField.exists_norm_lt F
    (show (0 : ℝ) < (max B 1)⁻¹ by positivity)
  have ht1 : ‖t‖ ≤ 1 := ht.le.trans ((inv_le_one₀ (by positivity)).2 (le_max_right B 1))
  have htB : B * ‖t‖ ≤ 1 := calc
    B * ‖t‖ ≤ max B 1 * (max B 1)⁻¹ := by
      exact mul_le_mul (le_max_left B 1) ht.le (norm_nonneg _) (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)
  refine ⟨(fun z : C => t⁻¹ • z) '' K, hK.image (continuous_const_smul _), ?_⟩
  intro y g hy
  let p := (Algebra.lmul F A (y : A)).charpoly
  have hpm : p.Monic := LinearMap.charpoly_monic _
  have hpd : p.natDegree = Module.finrank F A := LinearMap.charpoly_natDegree _
  have hp : aeval y p = 0 := by
    apply (Subtype.val_injective : Function.Injective (fun z : C => (z : A)))
    change C.val (aeval y p) = C.val 0
    rw [← aeval_algHom_apply, map_zero]
    exact aeval_charpoly_lmul F (y : A)
  have hcoeff (i : ℕ) : ‖(p.scaleRoots t).coeff i‖ ≤ 1 := by
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 :=
        ⟨p.natDegree - i - 1, by omega⟩
      have hb := hB (conjugationHomeomorph g (y : A)) hy
      rw [charpolyCoefficients_conjugation] at hb
      have hB0 : 0 ≤ B := (norm_nonneg _).trans hb
      have hbi : ‖p.coeff i‖ ≤ B :=
        (norm_le_pi_norm _ (⟨i, hpd ▸ hi⟩ : Fin (Module.finrank F A))).trans hb
      rw [coeff_scaleRoots, norm_mul, norm_pow, hk, pow_succ, ← mul_assoc]
      calc
        ‖p.coeff i‖ * ‖t‖ ^ k * ‖t‖ ≤ B * 1 * ‖t‖ := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) ht1
        _ ≤ 1 := by simpa using htB
    · rw [coeff_scaleRoots_natDegree, hpm.leadingCoeff, norm_one]
    · rw [coeff_scaleRoots, coeff_eq_zero_of_natDegree_lt hi, zero_mul, norm_zero]
      exact zero_le_one
  obtain ⟨u, hu⟩ := hroot (t • y) (p.scaleRoots t) ((monic_scaleRoots_iff t).2 hpm)
    hcoeff (by simpa only [Algebra.smul_def] using scaleRoots_aeval_eq_zero (r := t) hp)
  have hconj : conjugationHomeomorph u (t • y) = t • y := by
    rw [conjugationHomeomorph_apply, hcomm (u : C) (t • y), mul_assoc, Units.mul_inv, mul_one]
  refine ⟨t • y, hconj ▸ hu, ?_⟩
  change t⁻¹ • (t • y) = y
  rw [smul_smul, inv_mul_cancel₀ (norm_pos_iff.mp ht0), one_smul]

end Langlands.HarmonicAnalysis.UnitConjugation
