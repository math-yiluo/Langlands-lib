# Restricted cyclic stable descent from the local matching of cusp forms

The module `Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentReduction` states
and proves that the local matching of cusp forms for a `σ`-stable supercuspidal
representation implies the restricted cyclic stable descent.

## The statement

`RestrictedCyclicStableDescentReductionStatement.{uF, uE, uV, uW}` is the proposition

`TwistedSupercuspidalCuspFormMatchingStatement.{uF, uF, uF} →
RestrictedCyclicStableDescentStatement.{uF, uE, uV, uW}`.

- The premise, `Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingStatement`, is the
  matching of cusp forms. Let `K` be a nonarchimedean local field of characteristic zero and
  `L` a field that is a cyclic `K`-algebra of degree `l` with generator `σ`. Let `τ` be an
  irreducible supercuspidal representation of `GL_n(L)` with an isomorphism `A` of `τ` onto
  `τ^σ`. Then for all Haar measures there are concordant Schwartz–Bruhat functions `φ` on
  `GL_n(L)` and `f` on `GL_n(K)`, both with vanishing constant terms, such that
  `tr(τ(φ) ∘ A) ≠ 0`. The premise is taken with `K`, `L` and the space of `τ` all in the
  universe `uF` of the base number field. This is the form that
  `cyclicStableCuspidalDescentAtNonsplitPlacesReduction` uses when both number fields lie in
  `uF`.
- The conclusion is `RestrictedCyclicStableDescentStatement` at its four independent
  universes. It is the existence clause of Arthur–Clozel, Theorem III.4.2(d), for CM fields
  `F ⊂ E` with `E/F` Galois of prime degree, and for a cuspidal realization `T` over `E`. The
  class of `T` has unitary central character, is stable under `Gal(E/F)`, and is
  supercuspidal at the unique places `w₀` and `wc` of `E` above a finite place `v₀` of `F`
  and above its complex conjugate `c(v₀) ≠ v₀`. The conclusion is that the class of `T` is a
  weak base change of a cuspidal class over `F`.

The statement is derived. It is an implication between two Library statements, obtained by
following the proof below. Arthur and Clozel prove Theorem III.4.2(d) from the comparison of
the discrete parts of the two trace formulas. This implication instead follows the simple
trace formula comparison of their §I.6.3, applied at the two non-split places.

## The proof

`restrictedCyclicStableDescentReduction` proves the statement. The proof composes two results.
`cyclicStableCuspidalDescentAtNonsplitPlacesReduction.{uF, uV, uW}` turns the premise into the
two-place descent `CyclicStableCuspidalDescentAtNonsplitPlacesStatement.{uF, uV, uW}`.
`restrictedCyclicStableDescent_of_twoNonsplitPlaces` derives the restricted descent from it.
The two-place descent is stated for number fields in one universe, a cyclic generator `σ`,
infinite places unramified in `E`, and two distinct finite places `v`, `v'` with a single
place of `E` above each. It also needs a spectral presentation of `T` whose local components
at these two places are supercuspidal. Its conclusion is a cuspidal realization over the base
with unitary central character, of which `T` is a weak base change. The three declarations
below supply its hypotheses.

1. `exists_presentation_supercuspidal_pair` (private) finds one spectral presentation of `T`
   whose local components at both given places are supercuspidal. For each place,
   `IsoClass.hasSupercuspidalComponent_iff` gives a presentation that is supercuspidal there.
   `cuspidalAllLocalIrreduciblePresentationExistence` gives a presentation `P₁` whose local
   components are all irreducible and admissible. `CuspidalSpectralPresentation.exists_small`
   moves `P₁` into the universe `uW` and keeps this property. At each place,
   `CuspidalSpectralPresentation.localComponent_isoClass_eq` identifies the isomorphism class
   of the local component of this presentation with that of the given one. Supercuspidality
   passes along this identification (`LocalRealization.IsSupercuspidal.of_isoClass_eq`).
2. `exists_restrictedCyclicStableDescent` checks the hypotheses of the two-place descent for
   the CM data. `Gal(E/F)` has prime order `[E : F]` (`IsGalois.card_aut_eq_finrank`), so it
   is cyclic. A generator `σ` presents `E` as a cyclic `F`-algebra of degree `[E : F]`
   (`isCyclicAlgebra_of_galois_generator`). The CM field `F` is totally complex, so every
   infinite place of `E` restricts to a complex place of `F`. Such a place is unramified in
   `E` (`NumberField.InfinitePlace.isUnramified_iff`). The two places are `v := v₀` and
   `v' := c(v₀)`, distinct by hypothesis, with `w₀` and `wc` the unique places above them.
   Stability of `T` under every automorphism gives stability under `σ`. Step 1 supplies the
   presentation.
3. `exists_unitaryCuspidalDescent_of_twoNonsplitPlaces` moves the extension into the universe
   of the base field, applies the two-place descent there and transports the result back.
   - `HeckeCharacter.exists_algEquiv_baseUniverse` gives a field `E'` in the universe `uF` and
     an `F`-algebra isomorphism `e : E ≃ₐ[F] E'`. `E'` is a number field with compact adele
     quotient (`adeleQuotientCompact`) whose infinite places are unramified over `F`.
   - The generator becomes `σ' = e σ e⁻¹` (`AlgEquiv.autCongr`), and `σ'` presents `E'` as a
     cyclic algebra of the same degree: `e.autCongr` is a group isomorphism, so it keeps the
     order (`MulEquiv.orderOf_eq`), and the elements fixed by `σ'` are the images under `e`
     of those fixed by `σ`, which lie in `F`.
   - The places of `E` above `v` and `v'` go to places of `E'` above them
     (`finitePlaceEquiv` and `HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv`). Each image
     is again the only place above its place of `F`.
   - The realization and presentation are pulled back along `e⁻¹`:
     `T' = T.arithmeticComap e⁻¹` and `P' = P.arithmeticComap e⁻¹`.
     `arithmeticComapUnitaryCentralCharacter` keeps the unitary central character, and
     `arithmeticComap_localComponent_isSupercuspidal` keeps the two supercuspidal components.
     `T'` is an arithmetic transport of `T` along `e`
     (`IsoClass.isArithmeticTransport_arithmeticComap_symm`). Conjugating the stability of
     `T` under `σ` by this transport gives the stability of `T'` under `σ'`.
   - The two-place descent, applied to `E'/F`, gives a cuspidal realization `S` over `F` with
     unitary central character. It also gives spectral systems `s` of `S` and `t` of `T'` with
     `t` an arithmetic weak base change of `s`.
   - `SpectralSystem.IsArithmeticWeakBaseChangeOf.reindex_of_comm`, with the identity of `F`
     and `e⁻¹` on `E'`, reindexes `t` to the finite places of `E` and keeps the weak base
     change relation. `cuspidalSpectralArithmeticComap` shows that `s` is still a spectral
     system of `S`, and that the reindexed `t` is a spectral system of the pullback of `T'`
     along `e`. That pullback is the class of `T` (`IsoClass.arithmeticComap_arithmeticComap_symm`).
     So `T` is a weak base change of `S`.
4. `restrictedCyclicStableDescent_of_twoNonsplitPlaces` applies step 2 to the data of
   `RestrictedCyclicStableDescentStatement`. It keeps the isomorphism class of the descended
   realization and drops its unitary central character.

The CM structure of `E` and the conjugate self-duality of `T` are not used. The CM structure
of `F` enters only through the complex infinite places. The local extensions at `v₀` and
`c(v₀)` may be ramified.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula*, Annals of Mathematics Studies 120 (1989). Retained source
`arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.

- Chapter III, Theorem 4.2(d), printed p. 202, with the proof on pp. 203–210: if `Π` is
  cuspidal and `Π ≅ Π ∘ σ`, some cuspidal `π` lifts to `Π`. The conclusion of
  `RestrictedCyclicStableDescentStatement` is this existence clause, in the Library's
  vocabulary of weak base change.
- Chapter I, §6.3, printed pp. 54–57: the separation argument of the simple trace formula
  comparison, with split auxiliary places. `cyclicStableCuspidalDescentAtNonsplitPlacesReduction`
  adapts it to two places with a single place above each, using the local matching premise.
