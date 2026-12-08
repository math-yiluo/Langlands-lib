import Langlands.Representation.NormalizedIntertwining.Archimedean.RealLeviIntegralTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictCone
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentSimplePresentation

/-! Unnormalized real presentations by descent from the singleton strict-cone presentations. -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear BlockShape Langlands.Archimedean Langlands.LocalFactor.Archimedean
open RealLeviDistributions

set_option backward.isDefEq.respectTransparency false

local instance realUnnormalizedCompactMeasurable (n : ℕ) : MeasurableSpace (unitaryCompact ℝ n) := borel _
local instance realUnnormalizedCompactBorel (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

/-- Unnormalized archimedean intertwining presentations over `ℝ` for all irreducible
admissible blocks, obtained by distributing the real principal-series quotients. -/
theorem realUnnormalizedPresentationExistence : UnnormalizedPresentationExistenceFor ℝ := by
  intro μ N B π hπ σ
  choose η hη r D c ν hν hD hmaps hsurj using
    fun i => realPrincipalSeriesDistributionQuotient (B.size i) (π i) (hπ i)
  let χ : RealLeviCharacters B := ⟨η, hη⟩
  let Q : RealLeviDistributions B := ⟨r, D, c, ν, hν, hD⟩
  have hcommon : IsCommonRealLeviQuotient χ Q Q
      (π := π) (δ := π) (fun i => LinearEquiv.refl ℂ (π i).KFinite) := by
    refine ⟨fun i w => hmaps i w.val w.2, ?_, fun _ _ => rfl⟩
    intro i v
    obtain ⟨f, hf, he⟩ := hsurj i v.val v.2
    exact ⟨⟨f, hf⟩, he⟩
  let ρ := singletonPermutation B σ
  let πt := χ.fineBlocks
  have hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
      (permutedBlocks ρ πt : Blocks ℝ (singletons N)) (r := fun i => r (σ⁻¹ i))
      (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i)) := by
    change IsLeviQuotient _ _ (permutedBlocks (singletonPermutation B σ) χ.fineBlocks : Blocks ℝ (singletons N)) _ _ _
    rw [χ.permuted_fineBlocks σ]
    exact (hcommon.permute σ).left_quotient
  choose d hdmem hd using fun p => exists_realCharacterData_of_block (πt p) (χ.fineBlocks_admissible p)
  obtain ⟨P, hP⟩ := exists_real_singleton_strictConePresentation μ d
    (fun p => (χ.fineBlocks_admissible p).2) hd hdmem ρ
  let χ' (p : Fin N) := χ.fineCharacter (ρ⁻¹ p)
  obtain ⟨U, hU, -⟩ := exists_unnormalizedPresentation_of_leviQuotient μ B σ
    hcommon.left_quotient hQ' χ.fineCharacter χ.fineCharacter_apply χ.fineCharacter_mem
    χ' (fun p => χ.fineCharacter_apply (ρ⁻¹ p)) (fun p => χ.fineCharacter_mem (ρ⁻¹ p))
    P hP.isUnnormalizedPresentation (by
      intro L
      obtain ⟨k, hk⟩ := χ.exists_integrableLeviMajorants μ σ L
      refine ⟨k, fun s hs f hf W hW hL g => hk s ?_ ⟨f, hf⟩ W hW hL g⟩
      intro ij hij
      simpa only [Complex.sub_re] using hs ij hij)
  exact ⟨U, hU⟩

end Langlands.NormalizedIntertwining.Archimedean
