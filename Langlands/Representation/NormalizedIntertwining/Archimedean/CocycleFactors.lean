import Langlands.Group.GL.PermutationInversionComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor
import Langlands.Representation.Archimedean.ComplexLanglandsQuotientUniqueProof

/-! # Scalar factors in the archimedean intertwining cocycle -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

variable {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)
variable {m : ℕ} (u v : Equiv.Perm (Fin m))

/-- The numerators of the normalizing factors multiply for a length-additive product. -/
theorem normalizingNumerator_mul_of_length_additive
    (h : permutationInversionCount m (u * v) =
      permutationInversionCount m u + permutationInversionCount m v)
    (ds : Fin m → List S.Param) (s : Fin m → ℂ) :
    normalizingNumerator S (u * v) ds s =
      normalizingNumerator S v ds s * normalizingNumerator S u (ds ∘ v.symm) (s ∘ v.symm) := by
  exact prod_permutationInversions_mul_of_length_additive u v h
    (fun ij => (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator (1 + s ij.1 - s ij.2))

/-- The denominators of the normalizing factors multiply for a length-additive product. -/
theorem normalizingDenominator_mul_of_length_additive
    (h : permutationInversionCount m (u * v) =
      permutationInversionCount m u + permutationInversionCount m v)
    (ds : Fin m → List S.Param) (a : Fˣ) (s : Fin m → ℂ) :
    normalizingDenominator S (u * v) ds a s =
      normalizingDenominator S v ds a s *
        normalizingDenominator S u (ds ∘ v.symm) a (s ∘ v.symm) := by
  exact prod_permutationInversions_mul_of_length_additive u v h
    (fun ij => (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator (s ij.1 - s ij.2) *
      (S.pairEpsilon (ds ij.1) ((ds ij.2).map S.dual) a (s ij.1 - s ij.2) : ℂ))

/-- The Langlands parameters of a complex irreducible admissible block are permutation equivalent. -/
theorem IsComplexLanglandsParameter.perm {n : ℕ} {b : Block ℂ n}
    (hb : b.IsIrreducibleAdmissible) {ds es : List ComplexCharacterData}
    (hd : IsComplexLanglandsParameter b ds) (he : IsComplexLanglandsParameter b es) :
    ds.Perm es := by
  obtain ⟨hdRank, hdOrder, A, hA, hAi⟩ := hd
  obtain ⟨heRank, heOrder, B, hB, hBi⟩ := he
  exact complexLanglandsQuotientUnique n b.KFinite b.gkRep b.gkLie ds es A B
    (isComplexGKModule_kFinite b.space b.smooth (fun k _ => b.translate k) b.derivative)
    hb.1 hb.2 hdRank heRank hdOrder heOrder hA hAi hB hBi

/-- The normalizing factors over `ℂ` are independent of the chosen Langlands parameters. -/
theorem complexNormalizingFactors_eq {N : ℕ} {B : BlockShape N} {π : Blocks ℂ B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    {ds es : Fin B.length → List complexParameterSystem.Param}
    (hd : IsBlockParameters complexParameterSystem π ds)
    (he : IsBlockParameters complexParameterSystem π es)
    (σ : Equiv.Perm (Fin B.length)) (a : ℂˣ) (s : Fin B.length → ℂ) :
    normalizingNumerator complexParameterSystem σ ds s =
      normalizingNumerator complexParameterSystem σ es s ∧
    normalizingDenominator complexParameterSystem σ ds a s =
      normalizingDenominator complexParameterSystem σ es a s := by
  have hperm i := IsComplexLanglandsParameter.perm (hπ i) (hd i) (he i)
  have hL (i j : Fin B.length) :
      complexParameterSystem.pairL (ds i) ((ds j).map complexParameterSystem.dual) =
        complexParameterSystem.pairL (es i) ((es j).map complexParameterSystem.dual) :=
    complexPairLFactor_perm (hperm i) ((hperm j).map _)
  constructor
  · unfold normalizingNumerator
    apply Finset.prod_congr rfl
    intro ij _
    rw [hL]
  · unfold normalizingDenominator
    apply Finset.prod_congr rfl
    intro ij _
    rw [hL]
    exact congrArg (fun z : ℂˣ => _ * (z : ℂ))
      (complexPairEpsilon_perm (hperm ij.1) ((hperm ij.2).map _) a _ _ _)

end Langlands.NormalizedIntertwining.Archimedean
