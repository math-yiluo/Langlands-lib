import Langlands.Global.Arithmetic.HarrisConjugateSquareIntegrablePairStatement
import Langlands.Global.Arithmetic.HarrisConjugateSelfDualSupercuspidalConjPlaceProof
import Langlands.Global.Arithmetic.HarrisConjugateSelfDualUnitaryCentralCharacterProof
import Langlands.Global.Arithmetic.HarrisFiniteCharacterCorrectionProof
import Langlands.Automorphic.CuspidalAllLocalIrreduciblePresentationProof
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.CuspidalUnitaryForm

/-!
# The square-integrable conjugate pair of a conjugate self-dual cuspidal class: proof

A conjugate self-dual cuspidal class over a CM field with a supercuspidal component at `v`
also has one at `v̄ = conjPlace E v`. A presentation irreducible and admissible at every
finite place has the same local classes at `v` and `v̄`, hence is supercuspidal there. The
central character is unitary, so the local components are unitarizable, and a unitarizable
supercuspidal component is square-integrable modulo the centre.
-/

noncomputable section

universe u uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField Langlands.Automorphic

/-- **The square-integrable conjugate pair.** A conjugate self-dual cuspidal class with a
supercuspidal component at `v` has a representative and a presentation, irreducible and
admissible at every finite place, that is supercuspidal and square-integrable modulo the
centre at `v` and at `conjPlace E v`. -/
theorem conjugateSelfDualSquareIntegrablePair :
    ConjugateSelfDualSquareIntegrablePairStatement.{u, uV} := by
  intro E _ _ _ _ r c v hc hsc
  have hsc' := conjugateSelfDualSupercuspidalConjPlace.{u, uV} E r c v hc hsc
  obtain ⟨S, P₀, rfl, hP₀⟩ := hsc
  obtain ⟨P₁, hP₁⟩ :=
    (CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff.{u, uV} S
      (conjPlace E v)).mp hsc'
  obtain ⟨Q, hQ⟩ := cuspidalAllLocalIrreduciblePresentationExistence.{u, uV} E r S P₀
  have hU : S.realization.IsUnitarizable :=
    S.isUnitarizable_of_hasUnitaryCentralCharacter
      (conjugateSelfDualUnitaryCentralCharacter.{u} E r S hc)
  have hsup : ∀ (w : FinitePlace E) (P : CuspidalSpectralPresentation.{u, uV} S),
      (P.localComponent w).IsSupercuspidal → (Q.localComponent w).IsSupercuspidal := by
    intro w P hP
    obtain ⟨hI, -⟩ := id hP
    exact hP.of_isoClass_eq (P.localComponent_isoClass_eq Q w hI (hQ w).1)
  have hv := hsup v P₀ hP₀
  have hv' := hsup (conjPlace E v) P₁ hP₁
  exact ⟨S, Q, rfl, hQ, hv, hv',
    LocalRealization.isSquareIntegrable_of_isSupercuspidal hv
      (Q.localComponent_isUnitarizable hU v),
    LocalRealization.isSquareIntegrable_of_isSupercuspidal hv'
      (Q.localComponent_isUnitarizable hU (conjPlace E v))⟩

end Langlands.Global.Harris
