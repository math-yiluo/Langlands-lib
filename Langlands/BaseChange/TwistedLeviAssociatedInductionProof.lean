import Langlands.BaseChange.AssociatedLeviInductionFiniteLength
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof

/-!
# Twisted traces of normalized induction from associated Levi factors: proof

Proves `TwistedLeviAssociatedInductionStatement`, the identity `i_{G N(w)} ∘ w = i_{G M(w)}`
of Rogawski (1988), proof of Lemma 8.2, after Bernstein–Deligne–Kazhdan (1986), §5.4,
Lemma (iii), for the Levi products `∏ᵢ GL_{Bᵢ}(E)` over a cyclic extension, as an equality of
twisted distributions. The reduction `twistedLeviAssociatedInduction_of_localIntegrability`
derives it from local integrability of twisted characters, and
`twistedCharacterLocalIntegrability` (Clozel 1987, Theorem 1) proves that. See the paired
Markdown.
-/

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

/-- **Associated Levi factors give equal induced twisted traces.** Let `E/F` be a cyclic
extension of a characteristic-zero nonarchimedean local field with the entrywise action of `σ`
on the Levi product `M_B = ∏ᵢ GL_{Bᵢ}(E)`, and let `M = B.flatten Q` and `N = B.flatten S` be
two refinements conjugate by a permutation `w` in `blockWeyl B`. For a finite-length admissible
σ-pair `(ρ, a)` of `M`, let `ξ` be `ρ` and `ψ` the transport of `ρ` to `N` by the inverse Levi
conjugation, each twisted by its relative half modulus. Take coefficient twisting isomorphisms
`b` of `ξ` and `c` of `ψ` with the same underlying linear map as `a`, and give the relative
inductions of `ξ` from `M` and of `ψ` from `N` their induced σ-operators
`relInducedSigmaIntertwiner σ B M ξ b` and `relInducedSigmaIntertwiner σ B N ψ c`. Then the two
induced twisted distributions on `M_B` agree for every Haar measure (Rogawski 1988, proof of
Lemma 8.2; Bernstein–Deligne–Kazhdan 1986, Lemma 5.4(iii)). -/
theorem twistedLeviAssociatedInduction.{u', v', z'} :
    TwistedLeviAssociatedInductionStatement.{u', v', z'} :=
  twistedLeviAssociatedInduction_of_localIntegrability.{u', v', z'}
    twistedCharacterLocalIntegrability.{u', v', max v' z'}

end Langlands.BaseChange.TwistedLeviPaleyWiener
