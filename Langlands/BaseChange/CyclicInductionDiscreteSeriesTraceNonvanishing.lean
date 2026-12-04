import Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishingStatement
import Langlands.BaseChange.CyclicInductionGaloisCompatibility
import Langlands.BaseChange.CyclicInductionRegularDensity
import Langlands.BaseChange.DiscreteSeriesEllipticTraceSum
import Langlands.Representation.Character.TransportProof
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-!
# A transferable regular test function with nonzero trace on a discrete series

Proof of `CyclicInductionDiscreteSeriesTraceNonvanishingStatement` (Henniart–Herb 1995, §8.12).
The test function is the average over `Gal(E/F)` of a test function supported in the open set
of regular elliptic elements of `GL_m(E)` that are regular semisimple in `GL_{md}(F)`.
See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uW

/-- Henniart–Herb 1995, §8.12: every irreducible square-integrable representation `τ` of
`GL_m(E)` has a nonzero trace on some Schwartz–Bruhat function on `GL_m(E)` that is supported
in the elements regular semisimple in `GL_{md}(F)` and satisfies the transfer condition
`IsKappaTransferCompatible`.

The conjugates `τ ∘ τ'⁻¹` of `τ` by the entrywise action of the automorphisms `τ'` of `E/F` are
again irreducible and square-integrable, so some `f₀` supported in the open set `U` of regular
elliptic elements that are regular semisimple in `GL_{md}(F)` has `∑ τ', tr (τ ∘ τ'⁻¹)(f₀) ≠ 0`
(`exists_supported_sum_distribution_ne_zero`, using that `U` meets every neighbourhood of
every regular elliptic element). The average `f = ∑ τ', f₀ ∘ τ'` has `tr τ(f)` equal to this
sum, is invariant under the entrywise action of the generator, and vanishes off the
`Gal(E/F)`-saturation of `U`, so it satisfies the transfer condition
(`isKappaTransferCompatible_of_entrywiseAut`). -/
theorem cyclicInductionDiscreteSeriesTraceNonvanishing :
    CyclicInductionDiscreteSeriesTraceNonvanishingStatement.{u, v, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hσ hm κ _ hκ b e₀ he₀ hfix W _ _ τ hirr hτ
  have := LocalFieldTopology.generalLinear_t2Space E m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
  let _ : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have _ : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear m E) := borel _
  have _ : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  intro μH _
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  -- the entrywise Galois action on `GL_m(E)` and the conjugate representations
  let α : (E ≃ₐ[F] E) → (GeneralLinear m E ≃ₜ* GeneralLinear m E) :=
    fun τ' => TwistedVanDijk.entrywiseContinuousAut τ' m
  have hmp (τ' : E ≃ₐ[F] E) : MeasurePreserving (α τ') μH μH :=
    ⟨(α τ').continuous.measurable, TwistedVanDijk.map_entrywiseAut_eq τ' μH⟩
  have hmp' (τ' : E ≃ₐ[F] E) : MeasurePreserving (α τ').symm μH μH :=
    MeasurePreserving.symm (α τ').toHomeomorph.toMeasurableEquiv (hmp τ')
  let ρ : (E ≃ₐ[F] E) → Representation ℂ (GeneralLinear m E) W :=
    fun τ' => τ.comp (α τ').symm.toMonoidHom
  have hirrρ (τ' : E ≃ₐ[F] E) : (ρ τ').IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ (α τ').symm.toMulEquiv).2 hirr
  have hsqρ (τ' : E ≃ₐ[F] E) : IsSquareIntegrable (ρ τ') := by
    let := centralQuotientMeasurableSpace E m
    have := centralQuotientBorelSpace E m
    intro μ _
    exact isSquareIntegrableModCenter_comp_continuousMulEquiv τ (α τ').symm μ (hτ _)
  -- a test function on the regular elliptic, `GL_{md}(F)`-regular set
  obtain ⟨f₀, hf₀U, hf₀⟩ := exists_supported_sum_distribution_ne_zero hm μH ρ hirrρ hsqρ 1
    (isOpen_regularElliptic_restrictionRegular b m) (fun g hg => hg.1.1)
    (fun g hg N hN => exists_mem_regularElliptic_restrictionRegular hσ b hm hg hN)
  -- its Galois average
  let f : SchwartzBruhat (GeneralLinear m E) :=
    ∑ τ' : E ≃ₐ[F] E, Hecke.TestFunction.pullback (α τ').toHomeomorph f₀
  have hf (h : GeneralLinear m E) : f h = ∑ τ' : E ≃ₐ[F] E, f₀ (entrywiseAut τ' m h) := by
    simp only [f, Submodule.coe_sum, Finset.sum_apply]
    rfl
  have hne (h : GeneralLinear m E) (hh : f h ≠ 0) :
      ∃ τ' : E ≃ₐ[F] E, IsRegularElliptic (entrywiseAut τ' m h) ∧
        IsRegularSemisimple (restrictionEmbedding b m (entrywiseAut τ' m h)) := by
    rw [hf] at hh
    obtain ⟨τ', -, hτ'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    exact ⟨τ', hf₀U _ hτ'⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨τ', -, hreg⟩ := hne h hh
    have hconj := isRegularSemisimple_conj_iff (restrictionGaloisUnit b τ' m)⁻¹
      (restrictionEmbedding b m h)
    rw [inv_inv, ← restrictionEmbedding_entrywiseAut] at hconj
    exact hconj.1 hreg
  · refine isKappaTransferCompatible_of_entrywiseAut hσ hm κ hκ b he₀ hfix μH ?_ ?_
    · intro h
      rw [hf, hf]
      simp_rw [← entrywiseAut_mul_apply]
      exact Equiv.sum_comp (Equiv.mulRight σ₀) (fun τ' => f₀ (entrywiseAut τ' m h))
    · intro h hh
      obtain ⟨τ', hell, -⟩ := hne h hh
      exact (irreducible_charpoly_entrywiseAut_iff τ' h).1 hell.2
  · have htr (τ' : E ≃ₐ[F] E) :
        Character.distribution μH τ hτ.isAdmissible
            (Hecke.TestFunction.pullback (α τ').toHomeomorph f₀) =
          Character.distribution μH (ρ τ') (hsqρ τ').isAdmissible f₀ :=
      (Character.distribution_comp_automorphism μH τ (α τ').symm (hmp' τ') hτ.isAdmissible
        (hsqρ τ').isAdmissible f₀).symm
    simp only [f, map_sum, htr]
    exact hf₀

end Langlands.BaseChange
