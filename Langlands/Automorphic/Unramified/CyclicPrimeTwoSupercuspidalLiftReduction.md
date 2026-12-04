# The two-place reduction for cyclic weak lifting

`CyclicPrimeTwoSupercuspidalLiftReductionStatement.{uF, uE, uV, uW}` says that
`DiscreteSeriesSigmaLiftStatement`, `SigmaLiftSelfPairLFactorStatement` and
`CuspidalSigmaLiftExistenceStatement` imply
[`CyclicPrimeTwoSupercuspidalLiftStatement.{uF, uE, uV, uW}`](CyclicPrimeTwoSupercuspidalLiftStatement.md),
the cyclic weak lift of prime degree for a cusp that is supercuspidal at two
places. The theorem `cyclicPrimeTwoSupercuspidalLiftReduction` proves this
implication. This module does not prove the three local statements. The two field
universes and the two presentation universes in the conclusion are independent.
The three local inputs are used with both fields and the realized lower
representation space in the base field universe `uF`, and with the upper
representation space in `uW`.

## The same-universe lift

`exists_cyclicPrimeTwoSupercuspidalLift_sameUniverse` treats a Galois extension `L/F` of
number fields in the base field universe, with compact additive adele quotients
of `F` and `L`. It takes `DiscreteSeriesSigmaLiftStatement`,
`SigmaLiftSelfPairLFactorStatement` and `CuspidalSigmaLiftExistenceStatement`,
all at the base field universe, as premises. Its other data are a prime degree,
unramified infinite places, a character `η` with norm kernel `L`, and a cuspidal
realization `S` with unitary central character. It also takes two distinct finite
places `a` and `b` where `S` has supercuspidal components. At `a` the hypothesis
is the following: if exactly one place of `L` lies above `a`, then `S` has no
supercuspidal component isomorphic to its twist by `η`. The conclusion is a
cuspidal realization over `L` with unitary central character whose class is a
weak base change of the class of `S`.

The proof proceeds as follows.

1. Since `L/F` is Galois, its automorphism group has order equal to the degree
   (`IsGalois.card_aut_eq_finrank`). The degree is prime, so the group is cyclic
   (`isCyclic_of_prime_card`). A generator gives the cyclic algebra structure.
2. `cuspidalIrreducibleAdmissibleFiniteSliceExistence` and
   `exists_presentation_of_finiteSlice` give a presentation
   `P₀ : CuspidalSpectralPresentation.{uF, uF} S` with irreducible admissible
   local components. `CuspidalSpectralPresentation.exists_small` realizes its
   local factors in the presentation universe `uV`. The result is
   `P : CuspidalSpectralPresentation.{uF, uV} S`, again with irreducible
   admissible local components. The comparison uses `P` after the norm-power
   twist. The embedded local realizations `P.localComponent v` have their spaces
   in the form-space universe `uF`.
3. `cuspidalUnitaryNormPowerTwist` provides a unitary imaginary power `χ` of the
   idelic norm. Twisting by `χ` makes `S` trivial on the split centre.
4. The private lemma `isSupercuspidal_of_hasSupercuspidalComponent` shows that
   the presentation is supercuspidal at `a` and `b`.
   `heckeDeterminantTwistSupercuspidal` keeps this after the twist.
5. At `a`, the private lemma `exists_normTrivial_not_selfTwist` takes the local
   component `η_a` as the norm-trivial character when one place lies above `a`.
   Three lemmas give the two properties it needs.
   - `isNormTrivial_finiteComponent_unique` shows that `η_a` is trivial on norms
     from the completed tensor algebra. It uses
     `HeckeCharacter.finiteComponent_ker_eq_localNorm`, and it uses
     `localPlaceAboveEquiv` to identify the algebra norm with the norm of the
     completion.
   - `isoClass_ne_of_not_twistStable` shows that the twist of the component by
     `η_a` has a different class.
   - `not_selfTwist_heckeDeterminantTwist` shows that the twisted component is
     not isomorphic to its twist by `η_a`. The general lemma `untwist_selfEquiv`
     supplies the argument: a self-equivalence under one character survives
     twisting back by a common character.
6. `hasCyclicScalarDetectingFiniteTests`, applied to the three premises,
   constructs the matched finite test arrays at every level containing `a` and
   `b`, with the cuspidal tests at `a` and the elliptic tests at `b`.
   `cyclicScalarLiftOfMatchedFiniteTests` then gives a cuspidal realization over
   `L` with unitary central character whose class is a weak base change of the
   twisted class. It works from the lower spherical fibre of the factored simple
   trace comparison.
7. The private lemma `exists_lift_of_heckeDeterminantTwist` twists this lift by
   the norm pullback of `χ⁻¹`. It applies `heckeDeterminantTwist_isWeakBaseChangeOf`
   and `heckeDeterminantTwist_heckeDeterminantTwist_inv_cuspidal`. The result is
   a weak base change of the original class.
   `hasUnitaryCentralCharacter_heckeDeterminantTwist` shows that its central
   character is still unitary.

## The four-universe statement

The proof of `cyclicPrimeTwoSupercuspidalLiftReduction` first rewrites the
hypothesis at `a`. If `a` has two distinct places of `E` above it, then `a` does
not have exactly one. Otherwise `S` has no supercuspidal component at `a`
isomorphic to its twist by `η`. In both cases: if all places of `E` above `a`
coincide, `S` has no such component.

`HeckeCharacter.exists_algEquiv_baseUniverse` replaces `E` by an `F`-isomorphic
field `L` in the universe `uF`, with `e : E ≃ₐ[F] L`. This preserves the number
field and Galois structures and the prime degree. `adeleQuotientCompact` gives
the compact adele quotient of `L`. The private lemma
`isUnramifiedAtInfinitePlaces_of_algEquiv` transports unramifiedness at the
infinite places. An infinite place `w` of `L` is the pullback along `e⁻¹` of the
place `w ∘ e` of `E`, and Mathlib's `IsUnramified.comap_algHom` keeps
unramifiedness under such a pullback. `HeckeCharacter.range_ideleClassNorm_algEquiv`
shows that `η` still has norm kernel `L`. The isomorphism maps places of `E` above
`a` injectively to places of `L` above `a`
(`HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv`). Hence a unique place above
`a` in `L` gives a unique place above `a` in `E`, and the hypothesis at `a`
carries over.

`exists_cyclicPrimeTwoSupercuspidalLift_sameUniverse` gives a realization `U` over `L`. The
transport back to `E` follows `CyclicStableCuspidalSpectralComparisonUniverse`.

- Arithmetic pullback gives `U.arithmeticComap e`.
  `arithmeticComapUnitaryCentralCharacter` shows that its central character is
  unitary.
- `cuspidalSpectralArithmeticComap` transports the spectral presentations on
  both sides. `IsoClass.arithmeticComap_refl` covers the lower side.
- `SpectralSystem.IsArithmeticWeakBaseChangeOf.reindex_of_comm` transports the
  comparison of the two Satake systems.

The realization `U.arithmeticComap e` is the lift asserted by the statement.

## Source and scope

The conclusion is the Library's restricted existence statement corresponding to
Arthur–Clozel's Theorem III.4.2(a) under two-place hypotheses; its page explains
the correspondence. The proof is the simple trace formula argument described on
the page of the [restricted lifting proposition](RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.md),
with the two places `a` and `b` in place of the conjugate pair. Arthur and Clozel
prove the unrestricted theorem by a different route. They start from the identity
(4.1) = (4.2) of the discrete parts of the two trace formulas, at printed
pp. 203–204 (James Arthur and Laurent Clozel, Simple Algebras, Base Change, and
the Advanced Theory of the Trace Formula, Annals of Mathematics Studies 120,
1989; Theorem III.4.2(a) on printed p. 202; the proof of (a) ends on printed
p. 206). The construction uses unramifiedness at the infinite places for the
archimedean tests. It uses no CM condition, no complex conjugation of places, no
global hypothesis on a determinant self-twist and no hypothesis on monomial
origin.

See also: [the two-place lifting statement](CyclicPrimeTwoSupercuspidalLiftStatement.md),
[lower spherical fibre construction](../../TraceFormula/CyclicScalarLiftFromLowerFibre.md),
[lower local tests](../../TraceFormula/CyclicScalarLowerLocalTests.md).
