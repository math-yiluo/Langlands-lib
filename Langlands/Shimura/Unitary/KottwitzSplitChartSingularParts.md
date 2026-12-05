# The passage to all semisimple elements in Kottwitz's matching at the split charts, in five parts

`SplitChartSingularPassageStatement`
(`KottwitzSplitChartMatchingReduction.lean`) says: if Kottwitz's signed
matching `StableOrbitalMatchingAt B gamma` holds at every regular semisimple
element `gamma` of the base group `G(ℚ_p)` of a split chart, then it holds at
every element. The clause `StableOrbitalMatchingAt B gamma` assumes that
`gamma` is semisimple, so it holds trivially at elements that are not
semisimple, and the content is the passage from regular semisimple to all
semisimple elements. This module divides that passage into five statements
and proves that together they give `SplitChartSingularPassageStatement`. The
condensed form of this reduction is `SplitChartSingularPassagePartsStatement`,
proved by `splitChartSingularPassage_of_parts`. The module states the five
statements and proves none of them.

It imports `KottwitzSplitChartRegularParts.lean` and reuses from it the
predicates `StableClassIsConjugacyClassAt` and `NormFibreIsTwistedClassAt`,
the lemma `isStablyConjugate_refl`, and the lemmas
`ConjugacyRepresentatives.subsingleton_of_forall` and
`ConjugacyRepresentatives.isEmpty_of_empty`.

Throughout, `G` is `LocalPoints σ (rationalPrimePlace p)`, the group
`G(ℚ_p)` of the chart, and `D.ExtensionPoints` is the group `G(L)` over the
unramified extension `L` of the test datum `D`, with the Frobenius twist
`D.twist` and the ordered norm `D.norm`. The functions are
`f = complexHeckeFunction B.fj` on `G(ℚ_p)` and
`φ = complexHeckeFunction D.phi` on `G(L)`. An element `x` of `G(ℚ_p)` lies
in the stable class of `gamma` when `IsStablyConjugate gamma x`. An element
`delta` of `G(L)` lies in the norm fibre of `gamma` when
`D.IsNormOf gamma delta`, that is, when the ordered norm of `delta` is
conjugate to `gamma` in the geometric group.

## The parts at one element

Besides the two reused predicates, the module defines three predicates at
one element `gamma` of `G(ℚ_p)`.

- `SemisimpleOrbitalIntegrabilityAt B gamma` has two conjuncts. First, take
  `x` in the stable class of `gamma`, a right invariant Haar measure `mF` on
  `G(ℚ_p)` giving the hyperspecial level `c.level` volume one, a right
  invariant Haar measure `mx` on the centralizer of `x`, and a quotient
  measure `nx` compatible with them (`IsCompatible`). Then the orbital
  integrand `twistedOrbitFunction (MonoidHom.id G) x f` is integrable for
  `nx`. Second, the same holds for the twisted orbital integrand
  `twistedOrbitFunction D.twist delta φ` at every `delta` in the norm fibre,
  with Haar measures on `G(L)` giving `D.extensionSubgroup` volume one.
- `SingularOrbitalIdentityAt B gamma` takes the following data:
  - `x` in the stable class and `delta` in the norm fibre;
  - right invariant Haar measures `mF` on `G(ℚ_p)` and `mU` on `G(L)` giving
    `c.level` and `D.extensionSubgroup` volume one;
  - a tangent volume `V` at `gamma` (`CentralizerTangentVolume`,
    `KottwitzOrbitalCentralizer.lean`);
  - right invariant Haar measures `mx` on the centralizer of `x` and `md` on
    the twisted centralizer of `delta`, both normalized by `V`
    (`V.AssociatedOrdinaryHaar x mx` and `V.AssociatedTwistedHaar D delta md`);
  - compatible quotient measures `nx` and `nd`;
  - integrability of the two orbital integrands for `nx` and `nd`;
  - a centralizer model `IF` of `x` and a twisted centralizer model `IU` of
    `delta` (`CentralizerModel`).

  Its conclusion is

  `twistedOrbitalIntegral (MonoidHom.id G) x nx f =
  (-1) ^ (r(IF) - r(IU)) * twistedOrbitalIntegral D.twist delta nd φ`,

  where `r(I)` is `(GroupScheme.splitRank I.group).toNat` and the exponent is
  an integer.
- `SingularOrbitalVanishingAt B gamma`: if no element of `G(L)` lies in the
  norm fibre of `gamma`, take `x` in the stable class, a right invariant Haar
  measure on `G(ℚ_p)` giving `c.level` volume one, a right invariant Haar
  measure on the centralizer of `x`, and a compatible quotient measure for
  which the orbital integrand of `f` at `x` is integrable. Then the orbital
  integral of `f` at `x` is `0`.

In the last two predicates the integrability is a hypothesis, which the first
predicate supplies.

## Assembly at one element

`stableOrbitalMatchingAt_of_singularParts` proves
`StableOrbitalMatchingAt B gamma` from the five predicates at `gamma`:
`StableClassIsConjugacyClassAt gamma`, `NormFibreIsTwistedClassAt D gamma`,
`SemisimpleOrbitalIntegrabilityAt B gamma`, `SingularOrbitalIdentityAt B gamma`
and `SingularOrbitalVanishingAt B gamma`. The proof has four steps.

- *Representatives.* By the first predicate, the stable class of `gamma` is
  one conjugacy class, so `gamma` alone represents it. If the norm fibre has
  an element `delta`, then by the second predicate `delta` alone represents
  its twisted classes; otherwise the empty family does.
- *Given representatives.* Take any families `rF` and `rU` of
  representatives. By the first two predicates and `subsingleton_of_forall`,
  each has at most one member, and `rF` has one, the representative of the
  class of `gamma`. The third predicate, applied to the measures that the
  matching clause supplies, gives the integrability of every orbital
  integrand.
- *A norm.* If the norm fibre is not empty, `rU` has one member. Take the
  member `x` of `rF` and the member `delta` of `rU`. The matching clause
  supplies centralizer measures normalized by one tangent volume `V`, and
  centralizer models `IF` of `x` and `IU` of `delta`. With these, the
  orbital identity gives `O_x(f) = (-1) ^ (r(IF) - r(IU)) · TO_delta(φ)`.
  Each signed sum has one term, with the signs
  `centralizerSign Q IF.group _ = (-1) ^ (r(Q) - r(IF))` and
  `centralizerSign Q IU.group _ = (-1) ^ (r(Q) - r(IU))`. The two sums agree
  because the exponents add: `(r(Q) - r(IF)) + (r(IF) - r(IU)) = r(Q) - r(IU)`.
  The vanishing clause holds because its hypothesis is false.
- *No norm.* If the norm fibre is empty, `rU` is empty, so the twisted signed
  sum is `0`. The vanishing predicate makes the one ordinary orbital integral
  `0`, so the ordinary signed sum is `0` too.

The proof does not use that `gamma` is semisimple.

## The five global statements

Each global statement quantifies over the data of
`SplitChartSingularPassageStatement`:

- fields `E` and `K`, and the algebra `A` with its involution `σ`;
- the size `n` and a prime `p` with `IsSplitAbovePrime E K p`;
- a chart `c`, an embedding `θ`, and a CM section `Φ` with `hΦ`;
- a Hodge function `nfun`, a Frobenius power `j`, a test datum `D`, and a
  spherical base change `B`.

Each assumes `IsUnramifiedAt (rationalPrimePlace p) K` and `0 < j`, and
asserts the corresponding predicate at every `gamma` with
`IsSemisimple D.geometric gamma`. The last two statements also assume the
matching at the regular semisimple elements:

`∀ gamma, IsRegularSemisimple D.geometric gamma → StableOrbitalMatchingAt B gamma`.

This is the hypothesis of `SplitChartSingularPassageStatement`. The universe
parameters are those of `SplitChartSingularPassageStatement`.

| Statement | Predicate at semisimple `gamma` | Assumes the regular matching |
| --- | --- | --- |
| `SplitChartSemisimpleStableClassStatement` | `StableClassIsConjugacyClassAt gamma` | no |
| `SplitChartSemisimpleNormFibreStatement` | `NormFibreIsTwistedClassAt D gamma` | no |
| `SplitChartSemisimpleIntegrabilityStatement` | `SemisimpleOrbitalIntegrabilityAt B gamma` | no |
| `SplitChartSingularOrbitalIdentityStatement` | `SingularOrbitalIdentityAt B gamma` | yes |
| `SplitChartSingularOrbitalVanishingStatement` | `SingularOrbitalVanishingAt B gamma` | yes |

`SplitChartSingularPassagePartsStatement` is the implication from the five
statements to `SplitChartSingularPassageStatement`.
`splitChartSingularPassage_of_parts` proves it. At a semisimple `gamma` it
applies `stableOrbitalMatchingAt_of_singularParts` to the five predicates.

## Mathematical content of the parts

Over `ℚ̄_p` the group of the chart is a product of the similitude factor
`GL_1` and copies of `GL_n`. At a prime where every place of `E` above `p`
splits in `K`, `G(ℚ_p)` and `G(L)` are products of a multiplicative group and
general linear groups over finite extensions of `ℚ_p` and their unramified
extensions. The source is Arthur and Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (Annals of Mathematics Studies
120, 1989), Chapter 1.

- Part 1: a semisimple element of a general linear group is determined up to
  conjugacy over the base field by its characteristic polynomial, so stable
  conjugacy of semisimple elements is conjugacy.
- Part 2: the norm map is injective on twisted conjugacy classes (Arthur and
  Clozel, Chapter 1, Lemma 1.1 (ii), printed pp. 3–4). On the factor `GL_1`
  this is Hilbert's Theorem 90.
- Part 3: the conjugacy class of a semisimple element is closed, and the
  twisted class of an element with semisimple norm is closed. The functions
  are compactly supported and locally constant, so their orbit functions are
  compactly supported and continuous on the quotients.
- Parts 4 and 5: these are Arthur and Clozel, Chapter 1, Lemma 3.6, printed
  p. 26, with its proof on printed pp. 26–27. There, two functions are
  *associated* when their regular semisimple orbital integrals match
  (Proposition 3.1). Here the assumed regular matching plays that role. For
  `gamma = N(delta)` semisimple, the centralizer of `gamma` and the twisted
  centralizer of `delta` are products of multiplicative groups of central
  simple algebras. The twisted centralizer is an inner form of the
  centralizer, and the centralizer is a product of general linear groups,
  hence quasi-split. Lemma 3.6 gives `O_gamma(f) = e(delta) TO_delta(φ)` with
  Kottwitz's sign `e(delta) = (-1) ^ (r(G_gamma) - r(G_{delta σ}))`, where `r`
  is the `ℚ_p`-rank. The measures on the two centralizers must be compatible
  (Rogawski, *Representations of GL(n) and division algebras over a p-adic
  field*, Duke Math. J. 50 (1983), §3). Normalizing both by one tangent
  volume is such a choice. The vanishing at a `gamma` that is not a norm
  comes from the regular case by Shalika germs, because regular elements near
  `gamma` are not norms. The identity reduces by descent to the centralizers
  and then to Rogawski's comparison of orbital integrals at the identity of
  an inner form (Arthur and Clozel, Lemma 3.7, printed p. 27, citing
  Rogawski, Lemma 3.3).
