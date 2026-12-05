import Langlands.Representation.NormalizedIntertwining.AdjointInputs
import Langlands.Representation.RankinSelberg.ConjugateLanglandsFactors
import Langlands.Representation.Plancherel.DiscreteSeriesOrbitSymmetry
import Langlands.Representation.Classification.BernsteinUnitaryIrreducibilityCriterionProof

/-!
# Complex conjugation of the factors of unitary pairs

An invariant positive Hermitian form identifies the conjugate representation
with the smooth contragredient. This realizes the pair with exchanged entries
as the conjugate of the original pair and lets the Langlands quotient
comparisons compute both factors.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Polynomial RankinSelberg

universe uF uV

private theorem contragredient_neg_one_smul
    {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {n : ℕ}
    (π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    {c : ℂ} (hc : letI := F.canonicalTopologicalData.topology
      ∀ v, π.representation (-1) v = c • v) :
    letI := F.canonicalTopologicalData.topology
    letI := F.canonicalTopologicalData.generalLinearTopologicalGroup n
    ∀ ℓ, π.contragredient.representation (-1) ℓ = c • ℓ := by
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.generalLinearTopologicalGroup n
  change ∀ ℓ, π.contragredient.representation (-1) ℓ = c • ℓ
  intro ℓ
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change ℓ.val (π.representation (-1)⁻¹ v) = c • ℓ.val v
  rw [inv_neg_one, hc, map_smul]

/-- Conjugate the coefficients of the L-polynomial and of the epsilon monomial
for an exchanged unitary pair, with the central-character correction at `-1`. -/
theorem unitaryPairFactorConjugationProof : UnitaryPairFactorConjugationStatement.{uF, uV} := by
  intro p hp F ψ ν n t
  match n, t with
  | r + 1, s + 1 =>
    intro π π' hπ hπ'
    let := F.canonicalTopologicalData.topology
    let := F.canonicalTopologicalData.generalLinearTopologicalGroup (r + 1)
    let := F.canonicalTopologicalData.generalLinearTopologicalGroup (s + 1)
    obtain ⟨b⟩ := hπ.2.2
    obtain ⟨b'⟩ := hπ'.2.2
    let J : (ConjSpace.rep π.representation).Equiv π.contragredient.representation :=
      Plancherel.conjEquivSmoothContragredient
        (Classification.generalLinear_compactOpen_cofinal F F.canonicalTopologicalData (r + 1))
        b hπ.2.1
    let J' : (ConjSpace.rep π'.representation).Equiv π'.contragredient.representation :=
      Plancherel.conjEquivSmoothContragredient
        (Classification.generalLinear_compactOpen_cofinal F F.canonicalTopologicalData (s + 1))
        b' hπ'.2.1
    let K : (ConjSpace.rep π'.contragredient.representation).Equiv π'.representation :=
      (ConjSpace.mapEquiv J'.symm).trans (ConjSpace.conjConjEquiv π'.representation)
    constructor
    · intro P P' h h'
      exact langlandsPairLPolynomial_conjugate_swap.{uF, uV, uV} F ψ ν J K h h'
    · intro c c' hc hc' e e' h h'
      exact langlandsPairEpsilonFactor_conjugate_swap.{uF, uV, uV} F ψ ν J K
        (contragredient_neg_one_smul F π hc) hc' h h'
  | 0, 0 | 0, _ + 1 | _ + 1, 0 =>
    intro π π' hπ hπ'
    exact ⟨fun _ _ h _ => False.elim h, fun _ _ _ _ _ _ h _ => False.elim h⟩

end Langlands.NormalizedIntertwining
