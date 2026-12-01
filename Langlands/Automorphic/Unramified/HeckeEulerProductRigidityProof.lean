import Langlands.Automorphic.Unramified.HeckeCharacterRigidityStatement
import Langlands.Automorphic.Unramified.HeckeLocalComponentRigidityProof
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.Unramified.IsobaricHeckeRankOneRecovery
import Langlands.Automorphic.AssociatedPresentationSpectrum
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.HeckeNormTwist

/-!
# Euler-product rigidity for finite families of Hecke characters

Two finite families of Hecke characters of a number field, unramified outside a finite set `S`
of finite places, whose products of rank-one Euler polynomials `∏ (1 - χ_v(ϖ) X)` agree at
every finite place outside `S` and every uniformizer `ϖ`, agree up to a bijection of their index
sets. The proof realizes each Hecke character as the rank-one cuspidal class of its automorphic
`GL(1)` realization, applies Euler-polynomial constituent recovery for cuspidal classes, and
shows that the rank-one class determines the character.
-/

noncomputable section

universe u

set_option autoImplicit false

namespace Langlands.Automorphic.RankOneHecke

open Langlands.Global Langlands.Unramified

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

/-- If the `GL(1)` realizations of `χ` and `η` have the same isomorphism class, then `χ` and
`η` take the same value at the canonical uniformizer of almost every finite completion. -/
theorem eventually_finiteUniformizerValue_eq_of_isoClass_eq {χ η : HeckeCharacter F}
    (h : (cuspidal χ).isoClass = (cuspidal η).isoClass) :
    ∀ᶠ v in Filter.cofinite, χ.finiteUniformizerValue v = η.finiteUniformizerValue v := by
  have hη : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{u, 0} (cuspidal χ).isoClass
      (presentation.{u, 0} η).spectralSystem := by
    rw [h]
    exact ⟨cuspidal η, presentation.{u, 0} η, rfl, rfl⟩
  obtain ⟨P, hP⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff _ _).mp hη
  have hsame := (presentation.{u, 0} χ).spectralSystem_sameEulerPolynomials P
  rw [hP] at hsame
  filter_upwards [hsame,
    (presentation.{u, 0} χ).spectralSystem.exceptional.eventually_cofinite_notMem,
    (presentation.{u, 0} η).spectralSystem.exceptional.eventually_cofinite_notMem]
    with v hv hχv hηv
  have hpoly := hv hχv hηv
  rw [presentation_eulerPolynomial, presentation_eulerPolynomial] at hpoly
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff 1) hpoly
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul_X] at hc
  apply Units.ext
  simpa using hc

/-- The isomorphism class of the `GL(1)` realization determines the Hecke character. -/
theorem isoClass_cuspidal_injective :
    Function.Injective fun χ : HeckeCharacter F => (cuspidal χ).isoClass := by
  intro χ η h
  classical
  obtain ⟨Sχ, hSχ⟩ := HeckeFunctionalEquation.exists_finset_isUnramifiedAt F χ
  obtain ⟨Sη, hSη⟩ := HeckeFunctionalEquation.exists_finset_isUnramifiedAt F η
  have hev := eventually_finiteUniformizerValue_eq_of_isoClass_eq h
  have hfin := Filter.eventually_cofinite.mp hev
  refine Unramified.heckeLocalComponentRigidity F χ η (hfin.toFinset ∪ Sχ ∪ Sη) ?_
  intro v hv
  simp only [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    not_not] at hv
  obtain ⟨⟨hvalue, hvχ⟩, hvη⟩ := hv
  refine ⟨hSχ v hvχ, hSη v hvη, ?_⟩
  let ϖ : (FiniteCompletion F v)ˣ :=
    (CompletionPadic.padicField v).canonicalTopologicalData.uniformizerUnit
  have hϖ : Valued.v (ϖ : FiniteCompletion F v) = WithZero.exp (-1 : ℤ) :=
    CompletionPadic.valued_uniformizerUnit_padicFieldAt v rfl
  refine HeckeCharacter.finiteComponent_ext_of_generator v _ _ (hSχ v hvχ) (hSη v hvη) ϖ⁻¹
    ?_ ?_
  · rw [Units.val_inv_eq_inv_val, map_inv₀, hϖ, ← WithZero.exp_neg, neg_neg]
  · rw [map_inv, map_inv]
    exact congrArg (·⁻¹) hvalue

/-- The rank-one cuspidal class `cuspidalClass χ` determines the Hecke character `χ`. -/
theorem cuspidalClass_injective :
    Function.Injective (cuspidalClass : HeckeCharacter F → PositiveRankCuspidalClass F) :=
  fun _ _ h => isoClass_cuspidal_injective
    (PositiveRankCuspidalClass.ofFixedRank_injective 0 h)

end Langlands.Automorphic.RankOneHecke

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Unramified

/-- Equality of the unramified products of rank-one Euler polynomials determines a finite
family of Hecke characters up to reindexing, multiplicities included. -/
theorem heckeEulerProductRigidity : HeckeEulerProductRigidityStatement.{u} := by
  intro K _ _ r s χ η S _ _ hE
  let : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have hsame : SpectralSystem.SameEulerPolynomials
      (SpectralSystem.finiteSum fun i => RankOneHecke.cuspidalSystem.{u, 0} (χ i))
      (SpectralSystem.finiteSum fun j => RankOneHecke.cuspidalSystem.{u, 0} (η j)) := by
    filter_upwards [S.eventually_cofinite_notMem] with v hvS
    intro hs ht
    refine (SpectralSystem.finiteSum_eulerPolynomial _ v hs).trans
      (Eq.trans ?_ (SpectralSystem.finiteSum_eulerPolynomial _ v ht).symm)
    simp only [RankOneHecke.cuspidalSystem_eulerPolynomial]
    exact hE v hvS _ (CompletionPadic.valued_uniformizerUnit_padicFieldAt v rfl)
  obtain ⟨e, he⟩ := (cuspidalSpectralRigidity.{u, 0}).2.2 K r s
    (fun i => RankOneHecke.cuspidalClass (χ i)) (fun j => RankOneHecke.cuspidalClass (η j))
    (fun i => RankOneHecke.cuspidalSystem.{u, 0} (χ i))
    (fun j => RankOneHecke.cuspidalSystem.{u, 0} (η j))
    (fun i => RankOneHecke.cuspidalClass_hasSpectralSystem (χ i))
    (fun j => RankOneHecke.cuspidalClass_hasSpectralSystem (η j)) hsame
  exact ⟨e, fun i => RankOneHecke.cuspidalClass_injective (he i)⟩

end Langlands.Automorphic.Unramified
