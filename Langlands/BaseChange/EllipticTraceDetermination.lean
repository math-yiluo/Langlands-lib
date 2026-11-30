import Langlands.BaseChange.EllipticTraceDeterminationReduction
import Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof

/-!
# Elliptic determination of traces on `GL_n` over a p-adic field

For a nonarchimedean local field `F` of characteristic zero and `0 < n`, a finite linear
combination of the characters of irreducible admissible representations of `GL_n(F)` that
vanishes on every test function supported in the regular elliptic set vanishes on every test
function whose orbital integrals vanish off the regular elliptic set
(`EllipticTraceDeterminationStatement`; Arthur–Clozel 1989, Chapter 1, proof of Lemma 2.12).

`characterLocalIntegrability` proves Harish-Chandra's local integrability of the characters of
`GL_n(F)` (Harish-Chandra 1999, Theorem 16.3) as the degree-one case of the local integrability
of twisted characters (`twistedCharacterLocalIntegrability`, through
`characterLocalIntegrability_of_twisted`). `ellipticTraceDetermination` applies the implication
`ellipticTraceDeterminationFromLocalIntegrability` to it. See the paired Markdown.
-/

namespace Langlands.BaseChange

/-- **Local integrability of characters** (Harish-Chandra 1999, Theorem 16.3). For a
nonarchimedean local field `F` of characteristic zero, the character of every irreducible
admissible representation of `GL_n(F)` is represented by a function, locally integrable for
every Haar measure, that is locally constant near every regular semisimple element. It is the
case of the trivial automorphism of `F` and the identity intertwiner in
`twistedCharacterLocalIntegrability`. -/
theorem characterLocalIntegrability.{u, uV} : CharacterLocalIntegrabilityStatement.{u, uV} :=
  characterLocalIntegrability_of_twisted twistedCharacterLocalIntegrability.{u, u, uV}

/-- **Elliptic determination of traces** (Arthur–Clozel 1989, Chapter 1, proof of Lemma 2.12;
Henniart–Lemaire 2011, II.2.10 (2)). For a nonarchimedean local field `F` of characteristic
zero, `0 < n` and a Haar measure `μ` on `GL_n(F)`: if a finite combination
`∑ i, a i * tr (ρ i)(f)` of characters of irreducible admissible representations vanishes on
every Schwartz–Bruhat `f` supported in the regular elliptic set, it vanishes on every
Schwartz–Bruhat `f` whose orbital integrals vanish at every regular semisimple element that is
not regular elliptic. -/
theorem ellipticTraceDetermination.{u, uI, uV} : EllipticTraceDeterminationStatement.{u, uI, uV} :=
  ellipticTraceDeterminationFromLocalIntegrability characterLocalIntegrability.{u, uV}

end Langlands.BaseChange
