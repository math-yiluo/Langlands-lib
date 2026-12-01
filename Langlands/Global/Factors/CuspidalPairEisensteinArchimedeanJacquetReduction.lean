import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetIntegrand

/-! # Reduction of the archimedean numerator to the Jacquet integral

The finite-place spheres are fixed using a nonzero Whittaker coefficient in each
cuspidal realization. Any archimedean section from the Jacquet assertion then lifts
to an adelic section at those spheres and gives the same integral. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open scoped Classical Matrix.Norms.Operator

namespace Langlands.Global

open MeasureTheory NumberField CuspidalPairEisenstein CuspidalPairEisenstein.ArchimedeanJacquet
open Automorphic (CuspidalOperatorRealization)
open RankinSelbergGlobal (IsStandardAdditiveCharacter)
open RankinSelbergGlobal.ArchimedeanWhittakerEvaluation (coefficient)
open FiniteAdelicGL

private theorem whittakerSpace_ne_bot_of_coefficient {F : Type u} [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] {n : ℕ} (T : CuspidalOperatorRealization F n)
    (ψ : AddChar (Adeles F) ℂ) (hψ : IsStandardAdditiveCharacter F ψ) {S : Finset (FinitePlace F)}
    {x : T.Space} (hx : RankinSelbergGlobal.IsSphericalOutside F T S x)
    (hw : coefficient T ψ hψ 1 x ≠ 0) :
    whittakerSpace T ψ hψ S ≠ ⊥ := by
  intro h
  have hmem : coefficient T ψ hψ 1 x ∈ whittakerSpace T ψ hψ S :=
    Submodule.mem_map_of_mem hx
  rw [h, Submodule.mem_bot] at hmem
  exact hw hmem

set_option maxHeartbeats 2000000 in
/-- The archimedean Jacquet assertion for the actual cuspidal Whittaker spaces implies the
adelic archimedean numerator assertion, with a single finite exceptional set. -/
theorem cuspidalPairEisensteinArchimedeanJacquetReduction
    (hJacquet : CuspidalPairEisensteinArchimedeanJacquetStatement.{u}) :
    CuspidalPairEisensteinArchimedeanNumeratorStatement.{u} := by
  intro F _ _ _ r t T T' hT hT' ψ hψ
  obtain ⟨x₀, hx₀⟩ := exists_coefficient_ne_zero T ψ hψ
  obtain ⟨y₀, hy₀⟩ := exists_coefficient_ne_zero (dualRealization T') ψ hψ
  obtain ⟨S₁x, hxS₁⟩ := exists_isSphericalOutside T x₀
  obtain ⟨S₁y, hyS₁⟩ := exists_isSphericalOutside (dualRealization T') y₀
  let S := S₁x ∪ S₁y
  have hxS : RankinSelbergGlobal.IsSphericalOutside F T S x₀ :=
    IsSphericalOutside.mono Finset.subset_union_left hxS₁
  have hyS : RankinSelbergGlobal.IsSphericalOutside F (dualRealization T') S y₀ :=
    IsSphericalOutside.mono Finset.subset_union_right hyS₁
  have hW := whittakerSpace_ne_bot_of_coefficient T ψ hψ hxS hx₀
  have hW' := whittakerSpace_ne_bot_of_coefficient (dualRealization T') ψ hψ hyS hy₀
  refine ⟨S, fun s₀ hs₀ => ?_⟩
  obtain ⟨f, hf, c, hc, hca, hcn, σ, hσ⟩ := hJacquet F r t T T' hT hT' ψ hψ S hW hW' s₀ hs₀
  obtain ⟨I, hI, a, x, y, ha, hx, hy, hslice⟩ := hf.exists_sliceExpansion
  let U₁ := commonStabilizer T.realization x
  let U₂ := commonStabilizer (dualRealization T').realization y
  have hU₁ : ∀ v ∉ S, ∀ k ∈ localIntegral F (r + 1) v, localInclusion F (r + 1) v k ∈ U₁ :=
    fun v hv k hk => (mem_commonStabilizer T.realization x _).mpr fun i => hx i v hv k hk
  have hU₂ : ∀ v ∉ S, ∀ k ∈ localIntegral F (t + 1) v, localInclusion F (t + 1) v k ∈ U₂ :=
    fun v hv k hk =>
      (mem_commonStabilizer (dualRealization T').realization y _).mpr fun i => hy i v hv k hk
  obtain ⟨J, hJK, hJS, hJU⟩ := exists_cutoffLevel S U₁ U₂ hU₁ hU₂
  have hJ (i : I) : IsCutoffLevel J (x i) (y i) := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := hJU p hp
    exact ⟨(mem_commonStabilizer T.realization x _).mp hp₁ i,
      (mem_commonStabilizer (dualRealization T').realization y _).mp hp₂ i⟩
  let φi := fun i => (cutoffSection (hJ i) (ha i).continuous).val
  let φ := fun g => ∑ i, φi i g
  have hφ : IsSection T T' φ := by
    simpa only [one_mul] using
      (isSection_sum Finset.univ (fun _ : I => (1 : ℂ)) φi
        (fun i _ => isSection_cutoffSection hJK (hJ i) (ha i)))
  have hφS : IsSphericalSectionOutside T T' S φ := by
    simpa only [one_mul] using
      (isSphericalSectionOutside_sum Finset.univ (fun _ : I => (1 : ℂ)) φi
        (fun i _ => isSphericalSectionOutside_cutoffSection hJK (hJ i) (ha i).continuous hJS
          (hx i) (hy i)))
  refine ⟨φ, hφ, hφS, c, hc, hca, hcn, σ, fun s hs => ?_⟩
  have e : archimedeanOpenCellIntegrand ψ φ s = jacquetIntegrand ψ f.val s :=
    archimedeanOpenCellIntegrand_cutoff_sum hJ (fun i => (ha i).continuous) hf hslice hφ s
  obtain ⟨hint, hval⟩ := hσ s hs
  rw [archimedeanOpenCellIntegral, e]
  exact ⟨hint, hval⟩

end Langlands.Global
