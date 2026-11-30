# Elliptic determination of traces on `GL_n` over a p-adic field

The module `Langlands.BaseChange.EllipticTraceDetermination` proves
`EllipticTraceDeterminationStatement` (module
`Langlands.BaseChange.EllipticTraceDeterminationStatement`) at all of its universe parameters
`{u, uI, uV}`: `u` for the field, `uI` for the finite index type and `uV` for the
representation spaces.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero, `0 < n`, and `μ` a Haar
measure on `GL_n(F)` for its Borel σ-algebra. Let `ρ i` (`i` in a finite type `I`) be
irreducible admissible representations of `GL_n(F)` on complex vector spaces `V i`, and
`a : I → ℂ`. If `∑ i, a i * tr ρ_i(f) = 0` for every Schwartz–Bruhat function `f` supported in
the regular elliptic set (`IsEllipticSupported f`), then `∑ i, a i * tr ρ_i(f) = 0` for every
Schwartz–Bruhat `f` whose orbital integrals for `μ` vanish at every regular semisimple element
that is not regular elliptic (`OrbitalIntegralsVanishOffElliptic μ f`). Here `tr ρ_i(f)` is
`Character.distribution μ (ρ i) (hρ i) f`.

## Theorems

- `characterLocalIntegrability.{u, uV} : CharacterLocalIntegrabilityStatement.{u, uV}`
  (Harish-Chandra 1999, Theorem 16.3). For a nonarchimedean local field `F` of characteristic
  zero and every `n`, the character of every irreducible admissible representation of `GL_n(F)`
  on a complex space in universe `uV` is represented by a function `Θ` that is locally
  integrable for every Haar measure (`IsCharacterFunction`) and locally constant near every
  regular semisimple element.
- `ellipticTraceDetermination.{u, uI, uV} : EllipticTraceDeterminationStatement.{u, uI, uV}`,
  the statement above.

## Proof

1. *Local integrability of characters.* `twistedCharacterLocalIntegrability` (module
   `Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof`) proves
   `TwistedCharacterLocalIntegrabilityStatement` at independent universes for the field, the
   cyclic algebra and the representation space: for a cyclic `F`-algebra `(E, σ, l)` with its
   module topology, every irreducible admissible representation `τ` of `GL_n(E)` and every
   isomorphism `A` of `τ` onto its σ-conjugate, the twisted character `f ↦ tr(τ(f) ∘ A)` is
   represented by a locally integrable function that is locally constant near every σ-regular
   element (Clozel 1987, Theorem 1; Arthur–Clozel 1989, Chapter 1, Proposition 2.2).
   `characterLocalIntegrability_of_twisted` (module
   `Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction`) specializes it to `E = F`,
   `σ = 1`, `l = 1` and the identity intertwiner, where twisted character functions are
   ordinary character functions (`isTwistedCharacterFunction_one_iff`) and every regular
   semisimple element is σ-regular. This gives `characterLocalIntegrability`, using the twisted
   statement at universes `{u, u, uV}`.
2. *Elliptic determination.* `ellipticTraceDeterminationFromLocalIntegrability` (module
   `Langlands.BaseChange.EllipticTraceDeterminationReduction`) proves
   `CharacterLocalIntegrabilityStatement.{u, uV} → EllipticTraceDeterminationStatement.{u, uI, uV}`.
   Its proof represents the combination `∑ i, a i * tr ρ_i` by `Θ = ∑ i, a i * Θ i`, with
   `Θ i` given by step 1. `Θ` vanishes at every regular elliptic element, by testing against
   indicators of small compact open sets in the open regular elliptic set. It is invariant under
   conjugation at regular semisimple elements because character values are unique and stable
   under conjugation. The Library's ordinary Weyl decomposition of integrals over the regular
   semisimple set then writes `∫ f Θ dμ` as a sum over the conjugacy classes of maximal tori of
   integrals of `Θ` against orbital integrals of `f` (Henniart–Lemaire 2011, II.2.10,
   formula (2)). Each term vanishes, on the elliptic part because `Θ` vanishes there and on the
   rest because the orbital integrals of `f` vanish. Applying this implication to
   `characterLocalIntegrability` gives `ellipticTraceDetermination`.

The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

- Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, notes by
  DeBacker and Sally, University Lecture Series 16, AMS 1999, Theorem 16.3, printed p. 75: the
  character of an admissible irreducible representation is a locally summable function,
  locally constant on the regular set.
- L. Clozel, *Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987),
  §3.3, Theorem 1: local integrability of twisted characters, the input of step 1.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.2.10, formula (2), printed p. 72: the
  Weyl integration formula for a conjugation-invariant locally integrable function, used in
  step 2.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies 120 (1989), Chapter 1: Proposition 2.2 (local
  integrability of twisted characters, the input of step 1), and the proof of Lemma 2.12,
  printed p. 19, which passes from the integral of a character against a function whose orbital
  integrals vanish off the elliptic set to the values of the character on the elliptic set.
