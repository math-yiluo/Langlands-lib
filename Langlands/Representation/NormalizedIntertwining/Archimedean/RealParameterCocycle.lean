import Langlands.LocalFactor.ArchimedeanPairFactor
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleContinuation

/-! # Length-additive real composition from permutation invariance of the parameters -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

/-- Permuting the real block parameters preserves the numerator and denominator
of each normalizing factor. -/
theorem realNormalizingFactors_eq_of_perm {m : ℕ} {ds es : Fin m → List RealBlock}
    (hperm : ∀ i, (ds i).Perm (es i))
    (σ : Equiv.Perm (Fin m)) (a : ℝˣ) (s : Fin m → ℂ) :
    normalizingNumerator realParameterSystem σ ds s =
      normalizingNumerator realParameterSystem σ es s ∧
    normalizingDenominator realParameterSystem σ ds a s =
      normalizingDenominator realParameterSystem σ es a s := by
  have hL (i j : Fin m) :
      realParameterSystem.pairL (ds i) ((ds j).map realParameterSystem.dual) =
        realParameterSystem.pairL (es i) ((es j).map realParameterSystem.dual) :=
    realPairLFactor_perm (hperm i) ((hperm j).map _)
  constructor
  · unfold normalizingNumerator
    exact Finset.prod_congr rfl fun ij _ => by rw [hL]
  · unfold normalizingDenominator
    refine Finset.prod_congr rfl fun ij _ => ?_
    rw [hL]
    exact congrArg (fun z : ℂˣ => _ * (z : ℂ))
      (realPairEpsilon_perm (hperm ij.1) ((hperm ij.2).map _) a _ _ _)

/-- The length-additive cocycle over `ℝ` given permutation invariance of the
Langlands parameter list of each inducing block. -/
theorem real_normalized_comp_of_length_additive_of_params_perm
    {N : ℕ} {B : BlockShape N} {π : Blocks ℝ B} {σ τ : Equiv.Perm (Fin B.length)}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hperm : ∀ i xs ys, IsRealLanglandsParameter (π i) xs →
      IsRealLanglandsParameter (π i) ys → xs.Perm ys)
    (a : ℝˣ)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    {R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))}
    (hP : IsNormalizedPresentation realParameterSystem a σ π P)
    (hQ : IsNormalizedPresentation realParameterSystem a (B := permutedShape B σ) τ
      (permutedBlocks σ π) Q)
    (hR : IsNormalizedPresentation realParameterSystem a (τ * σ) π R) :
    ∀ s, R.den s • (Q.num (permutedParameter σ s)).1.comp (P.num s).1 =
      (P.den s * Q.den (permutedParameter σ s)) • (R.num s).1 := by
  apply cleared_comp_of_nonempty_open (fun i => (hπ i).2)
  apply normalized_comp_on_open_of_length_additive realParameterSystem a hlen hP hQ hR
  intro ds es fs hds hes hfs s
  obtain ⟨hnum₃, hden₃⟩ := realNormalizingFactors_eq_of_perm
    (fun i => hperm i _ _ (hfs i) (hds i)) (τ * σ) a s
  obtain ⟨hnum₂, hden₂⟩ := realNormalizingFactors_eq_of_perm
    (ds := ds ∘ σ.symm) (es := es)
    (fun i => hperm (σ.symm i) _ _ (hds (σ.symm i)) (hes i))
    τ a (permutedParameter σ s)
  exact ⟨(hnum₃.trans
    (normalizingNumerator_mul_of_length_additive realParameterSystem τ σ hlen ds s)).trans
      (congrArg (normalizingNumerator realParameterSystem σ ds s * ·) hnum₂),
    (hden₃.trans
    (normalizingDenominator_mul_of_length_additive realParameterSystem τ σ hlen ds a s)).trans
      (congrArg (normalizingDenominator realParameterSystem σ ds a s * ·) hden₂)⟩

end Langlands.NormalizedIntertwining.Archimedean
