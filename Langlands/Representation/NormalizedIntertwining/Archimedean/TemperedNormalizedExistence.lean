import Langlands.Analysis.SeveralComplex.EntireIdentity
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence

/-! # Meromorphic normalized presentations for tempered blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Analysis.SeveralComplex

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Every tempered irreducible admissible block family has a normalized
meromorphic presentation for each permutation. -/
def TemperedNormalizedPresentationExistence (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ σ : Equiv.Perm (Fin B.length),
      ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
        IsNormalizedPresentation S a σ π P

private theorem temperedNormalizedPresentationExistence_of_unnormalized
    (hunn : UnnormalizedPresentationExistenceFor F)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hL : ∀ {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param),
      (∀ i x, x ∈ ds i → S.exponentRe x = 0) →
        normalizingNumerator S σ ds 0 ≠ 0) :
    TemperedNormalizedPresentationExistence S := by
  intro a N B π hπ σ
  obtain ⟨ds, hds⟩ := exists_temperedBlockParameters S (fun i => (hπ i).2)
  obtain ⟨P₀, hP₀⟩ := hunn (S.selfDualMeasure a) N B π (fun i => (hπ i).1) σ
  have hden : P₀.den ≠ 0 := by
    obtain ⟨t, ht⟩ := P₀.den_ne_zero
    exact fun h => ht (congrFun h t)
  have hopen : IsOpen {t | normalizingNumerator S σ ds t ≠ 0} :=
    isOpen_ne_fun (normalizingNumerator_differentiable σ ds).continuous continuous_const
  obtain ⟨t, ht, ht'⟩ := (dense_ne_zero P₀.den_differentiable hden).exists_mem_open
    hopen ⟨0, hL σ ds hds.2⟩
  have h : ∃ t, normalizingNumerator S σ ds t ≠ 0 ∧ P₀.IsRegularAt t := ⟨t, ht', ht⟩
  exact ⟨normalizePresentation P₀ (hε a) h,
    normalizePresentation_isNormalized hds.1 hP₀ (hε a) h⟩

/-- For real tempered blocks an unnormalized presentation suffices for
existence of a normalized presentation. -/
theorem realTemperedNormalizedPresentationExistence_of_unnormalized
    (hunn : UnnormalizedPresentationExistenceFor ℝ) :
    TemperedNormalizedPresentationExistence realParameterSystem := by
  apply temperedNormalizedPresentationExistence_of_unnormalized hunn realPairEpsilon_differentiable
  intro m σ ds hds
  exact (realNormalizingFactors_ne_zero_of_tempered σ ds 0 hds).1 (by simp)

/-- For complex tempered blocks an unnormalized presentation suffices for
existence of a normalized presentation. -/
theorem complexTemperedNormalizedPresentationExistence_of_unnormalized
    (hunn : UnnormalizedPresentationExistenceFor ℂ) :
    TemperedNormalizedPresentationExistence complexParameterSystem := by
  apply temperedNormalizedPresentationExistence_of_unnormalized hunn
    complexPairEpsilon_differentiable
  intro m σ ds hds
  exact (complexNormalizingFactors_ne_zero_of_tempered σ ds 0 hds).1 (by simp)

end Langlands.NormalizedIntertwining.Archimedean
