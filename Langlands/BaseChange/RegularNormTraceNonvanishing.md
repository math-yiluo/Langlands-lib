# Nonzero ordinary traces on regularly supported norm tests

The module `Langlands.BaseChange.RegularNormTraceNonvanishing` proves
`Langlands.BaseChange.RegularNormTraceNonvanishingStatement.{u, v, uV}` (module
`Langlands.BaseChange.RegularNormTraceNonvanishingStatement`) by the theorem
`Langlands.BaseChange.regularNormTraceNonvanishing`, with the three universes free: `u` of the
local field `F`, `v` of the cyclic algebra `E` and `uV` of the representation space.

## Statement proved

Let `F` be a nonarchimedean local field of characteristic zero, `E` a cyclic `F`-algebra with
group `⟨σ⟩` of order `l` and its module topology, and `n > 0`. For every irreducible admissible
complex representation `π` of `GL_n(F)` and every Haar measure `μ` on `GL_n(F)` there is a
Schwartz–Bruhat function `f` on `GL_n(F)` such that

1. `f` is supported in the regular semisimple set (`IsRegularSupported f`);
2. the orbital integrals of `f` vanish at the regular semisimple elements that are not norms
   from `GL_n(E)` (`VanishesOffNorms σ l μ f`);
3. `det g` lies in the norm group `N_{E/F}(E^×)` whenever `f g ≠ 0`;
4. `tr π(f) ≠ 0` (`Character.distribution μ π hπ f ≠ 0`).

## Proof

The proof composes three theorems of the Library.

1. `twistedCharacterLocalIntegrability` (module
   `Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof`) proves
   `TwistedCharacterLocalIntegrabilityStatement`: for a cyclic `F`-algebra `E` of group `⟨σ⟩`,
   every irreducible admissible representation `τ` of `GL_n(E)` and every isomorphism `A` of `τ`
   onto `τ^σ`, the twisted character `φ ↦ tr(τ(φ) ∘ A)` is represented by a function that is
   locally integrable for every Haar measure and locally constant near every σ-regular element
   (Clozel 1987, Theorem 1). It is used at the universes `u, u, uV`, that is with `E` in the
   universe of `F`.
2. `characterLocalIntegrability_of_twisted` (module
   `Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction`) specializes it to `E = F`,
   `σ = 1`, `l = 1` and the identity intertwiner, where twisted characters are ordinary
   characters and every regular semisimple element is σ-regular. This gives
   `CharacterLocalIntegrabilityStatement.{u, uV}`: the character of every irreducible admissible
   representation of `GL_n(F)` is represented by a locally integrable function `Θ` that is
   locally constant near every regular semisimple element (Harish-Chandra 1999, Theorem 16.3).
3. `regularNormTraceNonvanishingFromLocalIntegrability` (module
   `Langlands.BaseChange.RegularNormTraceNonvanishingReduction`) proves that
   `CharacterLocalIntegrabilityStatement.{u, uV}` implies
   `RegularNormTraceNonvanishingStatement.{u, v, uV}` for every universe `v`. Its argument: a
   compact open subgroup `J` inside a neighbourhood of `1` consisting of norms
   (Henniart–Lemaire 2011, II.6.7) fixes a nonzero vector of `π`, so the trace of `π` on the
   normalized indicator of `J` is the dimension of the `J`-fixed vectors and is nonzero; since
   the singular set is null, `Θ` is nonzero at some regular semisimple point of `J`, where it is
   locally constant; the indicator of a small compact open neighbourhood of that point inside `J`
   and the regular set has nonzero trace, and its support consists of norms, which gives
   properties 2 and 3.

The cyclic algebra `E` of the conclusion enters only in step 3, so its universe `v` is
independent of the universe `u` used in steps 1 and 2. The theorem uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Sources

- Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, notes by
  DeBacker and Sally, University Lecture Series 16, AMS, 1999: Theorem 16.3, printed p. 75,
  local integrability of characters and their local constancy on the regular set.
- L. Clozel, *Characters of non-connected, reductive p-adic groups*, Canadian Journal of
  Mathematics 39 (1987), §3.3, Theorem 1: local integrability of twisted characters.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mémoires de la SMF 124, 2011: II.6.7, printed p. 123, the
  neighbourhood of `1` consisting of norms, and II.6.13, printed pp. 129–130, where a pair of
  concordant functions with regular support and nonzero trace is used in the same way.
