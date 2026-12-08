import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardListBoundary
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictEqualReduction

/-! # Boundary injectivity for arbitrary real tempered blocks -/

noncomputable section

open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.Geometric Langlands.LocalFactor.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Real irreducible admissible tempered blocks admit an injective regular normalized
exchange value at zero real inversion differences. -/
def RealTemperedHasInjectiveValueOnEqualInversions : Prop :=
  ∀ (a : ℝˣ) (N : ℕ) (B : BlockShape N) (π : Blocks ℝ B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock realParameterSystem (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) →
      HasInjectiveNormalizedValue realParameterSystem a σ π s

/-- The value for the standard lists transfers to the given real tempered models. -/
theorem realTemperedHasInjectiveValueOnEqualInversions :
    RealTemperedHasInjectiveValueOnEqualInversions := by
  intro a N B π hπ σ s hs
  choose ds hds ht using fun i => (hπ i).2
  let x (i : Fin B.length) : Fin (ds i).length → RealBlock := (ds i).get
  have hlist (i : Fin B.length) : List.ofFn (x i) = ds i := List.ofFn_get _
  let C : BlockRefinement B := fun i =>
    { length := (ds i).length
      size := fun j => (x i j).rank
      positive := RealCartanBlockLayout.blockSizes_pos (x i)
      sum_eq := by rw [← RealCartanBlockLayout.realRank_ofFn, hlist]; exact (hds i).1 }
  let δ := realStandardListBlocks B ds
  have hxt (i : Fin B.length) (j : Fin (C i).length) : realBlockExponent (x i j) = 0 :=
    ht i _ (List.get_mem _ _)
  have hxp (i : Fin B.length) (j : Fin (C i).length) (d) (hd : x i j = RealBlock.induced d) :
      0 < d.weight := (hds i).2.2.1 d (hd ▸ List.get_mem (ds i) j)
  have hcanon := realStandardList_hasInjectiveNormalizedValue_on_equalInversions a C x
    (fun _ _ => rfl) hxt hxp σ s hs
  simp only [hlist] at hcanon
  obtain ⟨A, hA, hinj⟩ := hcanon
  have hδ (i : Fin B.length) : (δ i).IsIrreducibleAdmissible :=
    ⟨realTemperedStandardIrreducible (B.size i) (ds i) (hds i).1
      (fun x hx y hy => (ht i x hx).trans (ht i y hy).symm),
      realStandardAdmissible (B.size i) (ds i)⟩
  choose E hE using fun i => exists_realTemperedStandardBlockEquiv (hπ i).1 (hds i) (ht i)
  obtain ⟨D, hD, hDin⟩ := realNormalizedValueTransfer realUnnormalizedPresentationExistence
    a N B δ π hδ (fun i => (hπ i).1) E
    (fun i => (HarishChandraPair.mem_coefficientIntertwiners.mp (hE i)).1)
    (fun i X => (HarishChandraPair.mem_coefficientIntertwiners.mp (hE i)).2 (1 ⊗ₜ X)) σ s hA
  exact ⟨D, hD, hDin hinj⟩

/-- Every regular real tempered value at zero real inversion differences equals the
injective value obtained by standard-model transport. -/
theorem realTemperedInjectivityOnEqualInversions :
    TemperedInjectivityOnEqualInversions realParameterSystem := by
  intro a N B π hπ σ s hs A hA
  obtain ⟨D, hD, hinj⟩ := realTemperedHasInjectiveValueOnEqualInversions a N B π hπ σ s hs
  suffices A = D from this ▸ hinj
  refine normalizedValue_eq_of_normalizingNumerator_ne_zero ?_
    (fun hx hy => realPairLFactor_perm hx hy) (fun hx hy z => realPairEpsilon_perm hx hy a _ _ z)
    (realPairEpsilon_differentiable a) ?_ hA hD
  · intro i xs ys hx hy
    obtain ⟨ds, hd, ht⟩ := (hπ i).2
    exact (realLanglandsParameter_perm_of_tempered (hπ i).1 hd hx ht).symm.trans
      (realLanglandsParameter_perm_of_tempered (hπ i).1 hd hy ht)
  · intro ds hds
    have ht := realBlockParameters_tempered (fun i => (hπ i).1) (fun i => (hπ i).2) hds
    exact (realNormalizingFactors_ne_zero_of_tempered σ ds s ht.2).1
      (fun ij hij => le_of_eq (hs ij hij).symm)

end Langlands.NormalizedIntertwining.Archimedean
