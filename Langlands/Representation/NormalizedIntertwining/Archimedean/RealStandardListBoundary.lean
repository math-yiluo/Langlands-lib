import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardEqualInversions

/-! # Boundary injectivity for real tempered standard lists -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.Geometric Langlands.LocalFactor.Archimedean
open LeviTensor

/-- Lists of real unitary discrete blocks admit an injective normalized exchange value
at zero real inversion differences. -/
def RealStandardListBoundaryInjectivity : Prop :=
  ∀ (a : ℝˣ) {N : ℕ} {B : BlockShape N} (C : BlockRefinement B)
    (x : ∀ i, Fin (C i).length → RealBlock),
    (∀ i j, (x i j).rank = (C i).size j) →
    (∀ i j, realBlockExponent (x i j) = 0) →
    (∀ i j d, x i j = RealBlock.induced d → 0 < d.weight) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) →
      HasInjectiveNormalizedValue realParameterSystem a σ
        (realStandardListBlocks B (fun i => List.ofFn (x i))) s

set_option backward.isDefEq.respectTransparency false in
/-- The refined normalized value with zero real inversion differences descends to an
injective value on the original real tempered standard lists. -/
theorem realStandardList_hasInjectiveNormalizedValue_on_equalInversions :
    RealStandardListBoundaryInjectivity := by
  intro a N B C x hx ht hp σ s hs
  let D := B.flatten C
  let e := B.flattenBlockEquiv C
  let y := flattenBlockEntries B C x
  let τ := refinedPermutation B C σ
  let t := refinedParameter B C (fun _ _ => 0) s
  have hy (k : Fin D.length) : (y k).rank = D.size k := hx (e.symm k).1 (e.symm k).2
  have hdisc (k : Fin D.length) : IsRealUnitaryDiscreteBlock (y k) := by
    refine ⟨ht (e.symm k).1 (e.symm k).2, ?_⟩
    split
    · trivial
    · exact hp (e.symm k).1 (e.symm k).2 _ (by assumption)
  have hequal : ∀ kl ∈ permutationInversions D.length τ, (t kl.1 - t kl.2).re = 0 := by
    intro kl hkl
    have hc := (mem_refinedPermutationInversions_iff B C σ (e.symm kl.1) (e.symm kl.2)).mp (by
      change (e (e.symm kl.1), e (e.symm kl.2)) ∈ _
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hkl)
    simpa only [t, refinedParameter, Complex.ofReal_zero, add_zero, e] using hs _ hc
  obtain ⟨A, hA, hinj⟩ :=
    realStandardSingleton_hasInjectiveNormalizedValue_on_equalInversions a D y hy hdisc τ t hequal
  let hc := realStandard_refinementCarrierEqualities B C x hx σ s
  refine ⟨A.of_equal_carriers hc.1 hc.2,
    realStandardList_normalizedValue_of_refinement a C x hx ht hp σ s A hA, ?_⟩
  exact (inducedCarrierEquiv hc.2).injective.comp (hinj.comp (inducedCarrierEquiv hc.1).injective)

end Langlands.NormalizedIntertwining.Archimedean
