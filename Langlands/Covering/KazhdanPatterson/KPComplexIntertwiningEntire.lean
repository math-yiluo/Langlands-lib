import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictConeGammaFactors
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningGammaProduct
import Langlands.Covering.KazhdanPatterson.KPScaledComplexGamma
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneCharacterBlock
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictCone
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnsignedIntertwiningNumerator

/-! # Entire reciprocal Tate normalization of the complex intertwiner -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean BlockShape GLOneBlock

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1200000 in
/-- The product of reciprocal complex Tate factors at the root powers regularizes the
unsigned intertwining integral of a compact-finite flat family on the full parameter space. -/
theorem kpComplexIntertwiningEntire (n r : ℕ) (w : Equiv.Perm (Fin r))
    (k : Fin r → ℤ) (F : (Fin r → ℂ) → GeneralLinear r ℂ → ℂ)
    (hF : IsKPComplexFlatFamily k F)
    (hK : ∀ s, F s ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (GeneralLinear r ℂ))
      (unitaryCompact ℂ r)) (g : GeneralLinear r ℂ) :
    ∃ H : (Fin r → ℂ) → ℂ, Differentiable ℂ H ∧
      ∀ s ∈ kpComplexIntertwiningRegion w,
        Integrable (fun x : InversionRoot w → ℂ =>
          F s ((permutation r ℂ w)⁻¹ * ((inversionCoordinates w).symm x).val * g))
          (kpComplexCoordinateMeasure (InversionRoot w)) ∧
        H s = kpComplexIntertwiningGammaProduct n w k s * kpComplexIntertwiningIntegral w (F s) g := by
  let d (i : Fin r) := characterOfParams (k i) 0
  let η (i : Fin r) (z : ℂˣ) : ℂ := ((d i).character z : ℂ)
  have hη (i : Fin r) : IsSmoothCharacter (η i) :=
    isSmoothCharacter_complex _ (Units.continuous_val.comp (d i).character.continuous)
      (by simp [η]) (by simp [η])
  let π : Blocks ℂ (singletons r) := fun i => characterBlock (hη i)
  have hadm (i : Fin r) : IsAdmissibleGKModule (π i).gkRep :=
    (isIrreducibleAdmissible_characterBlock (hη i)).2
  have hχ (i : Fin r) (v : (π i).KFinite) (a : GeneralLinear 1 ℂ) :
      v.val a = (complexSingletonChar d i a : ℂ) * v.val 1 :=
    characterBlock_apply (hη i) v a
  have hχmem (i : Fin r) : (fun a => (complexSingletonChar d i a : ℂ)) ∈ (π i).space :=
    (detChar_mem_kFinite (hη i)).1
  have hTwist (s : Fin r → ℂ) :
      singletonTwistedCharacter (complexSingletonChar d) s = kpComplexCharacterFamily k s := by
    funext j z
    by_cases hj : j < r
    · have hdet : Matrix.GeneralLinearGroup.det (GeneralLinear.scalar z : GeneralLinear 1 ℂ) = z := by
        simp [GeneralLinear.scalar, Matrix.GeneralLinearGroup.det_scalar]
      have hangle : ((d ⟨j, hj⟩).character z : ℂ) =
          ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ k ⟨j, hj⟩ := by
        rw [(d ⟨j, hj⟩).character_eq]
        simp [d]
      simp only [singletonTwistedCharacter, kpComplexCharacterFamily, dite_eq_left hj,
        singletonCoordinateWeight, Pi.zero_apply, add_zero, complexSingletonChar,
        MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom, hdet, normalizedAbsUnits_apply,
        Complex.finrank_real_complex, kpComplexCharacter]
      change ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s ⟨j, hj⟩ * ((d ⟨j, hj⟩).character z : ℂ) = _
      rw [hangle, mul_comm]
    · simp [singletonTwistedCharacter, kpComplexCharacterFamily, hj]
  let f (s : Fin r → ℂ) : inducedKFinite π s := ⟨F s, by
    rw [inducedKFinite_singletons_eq_principalSeries (complexSingletonChar d) hχ hχmem, hTwist]
    exact ⟨hF.1 s, hK s⟩⟩
  have hf (s : Fin r → ℂ) : changeExponents (singletons r) π 0 s (f 0) = f s := by
    apply eq_of_kRestriction_eq (complexSingletonChar d) hχ
    funext a
    change exponentWeight (singletons r) (s - 0) a.val * F 0 a.val = F s a.val
    rw [exponentWeight_unitary, one_mul]
    exact hF.2 0 s a.val a.property
  obtain ⟨P, hP, -, hden⟩ :=
    exists_complex_singleton_strictConePresentation_with_weight complexStandardMeasure d hadm hχ hχmem w
  obtain ⟨N, hN, hNval⟩ := P.exists_entire_unsignedIntertwiningIntegral
    complexStandardMeasure w (complexSingletonChar d) hχ (f 0) g
  obtain ⟨R, hR, hRval⟩ := exists_differentiable_scaledGammaComplex_ratio n
  let a (ij : Fin r × Fin r) (s : Fin r → ℂ) :=
    s ij.1 - s ij.2 + ((k ij.2 - k ij.1).natAbs : ℂ) / 2
  let M (s : Fin r → ℂ) := ∏ ij ∈ permutationInversions r w, R (a ij s)
  have hM : Differentiable ℂ M := by
    have hRa (ij : Fin r × Fin r) : Differentiable ℂ (fun s => R (a ij s)) :=
      hR.comp (((differentiable_apply ij.1).sub (differentiable_apply ij.2)).add_const _)
    intro s
    exact (HasFDerivAt.finsetProd (u := permutationInversions r w)
      (g' := fun ij => fderiv ℂ (fun t => R (a ij t)) s)
      fun ij _ => (hRa ij s).hasFDerivAt).differentiableAt
  have hMD (s : Fin r → ℂ) :
      M s * P.den s = kpComplexIntertwiningGammaProduct n w k s := by
    dsimp only [M]
    rw [hden, kpComplexIntertwiningGammaProduct, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ij _ => ?_
    have hflip : (k ij.1 - k ij.2).natAbs = (k ij.2 - k ij.1).natAbs := by
      rw [← neg_sub (k ij.2) (k ij.1), Int.natAbs_neg]
    simp only [d, characterOfParams_weight, characterOfParams_exponent, add_zero, sub_zero,
      ComplexRankOneMoments.chartRegularizer, hflip]
    exact hRval (a ij s)
  refine ⟨fun s => M s * N s, hM.mul hN, ?_⟩
  intro s hs
  obtain ⟨hsr, hsi⟩ := hP s (fun ij hij => by
    obtain ⟨hij₁, hij₂⟩ := (mem_permutationInversions_iff r w ij).mp hij
    simpa [d] using hs ij.1 ij.2 hij₁ hij₂)
  have h := hNval s hsr hsi
  dsimp only at h
  rw [hf] at h
  refine ⟨h.1, ?_⟩
  change M s * N s = _
  rw [h.2, ← mul_assoc, hMD]
  rfl

end Langlands.KazhdanPatterson
