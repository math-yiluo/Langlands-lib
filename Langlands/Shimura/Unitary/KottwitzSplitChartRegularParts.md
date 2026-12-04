# The regular case of Kottwitz's matching at the split charts, in six parts

`SplitChartRegularStableOrbitalMatchingStatement`
(`KottwitzSplitChartMatchingReduction.lean`) is Kottwitz's signed matching
`StableOrbitalMatchingAt B gamma` at the regular semisimple elements `gamma`
of the base group `G(ℚ_p)` of a split chart. This module divides it into six
statements. Four concern the conjugacy classes, the signs and the measures,
and two concern the orbital integrals. The module proves that the six
statements together give `SplitChartRegularStableOrbitalMatchingStatement`.
It states the six statements and proves none of them.

Throughout, `G` is `LocalPoints σ (rationalPrimePlace p)`, the group
`G(ℚ_p)` of the chart, and `D.ExtensionPoints` is the group `G(L)` over the
unramified extension `L` of the test datum `D`, with the Frobenius twist
`D.twist` and the ordered norm `D.norm`. The functions are
`f = complexHeckeFunction B.fj` on `G(ℚ_p)` and
`φ = complexHeckeFunction D.phi` on `G(L)`.

## Representatives

Two lemmas about `ConjugacyRepresentatives twist X`, the finite families of
representatives of the twisted conjugacy classes in a set `X`
(`KottwitzStableOrbitalMatching.lean`):

- `ConjugacyRepresentatives.subsingleton_of_forall`: if any two elements of
  `X` are twisted conjugate, the family has at most one member, because its
  members are pairwise not twisted conjugate.
- `ConjugacyRepresentatives.isEmpty_of_empty`: if `X` is empty, the family is
  empty.

`isStablyConjugate_refl` says that every element of `G(ℚ_p)` is stably
conjugate to itself, by the identity of the geometric group.

## Norm associated Haar measures

`IsNormAssociatedHaar D x delta mx md`, for `x` in `G(ℚ_p)`, `delta` in
`G(L)`, a measure `mx` on the centralizer of `x` and a measure `md` on the
twisted centralizer of `delta`, says that some `y` in `G(L)` satisfies
`y⁻¹ N(delta) y = x` in `G(L)`, and that the image of `md` under
`g ↦ y⁻¹ g y` equals the image of `mx` under the inclusion of `G(ℚ_p)` in
`G(L)`. Both images are measures on `G(L)`. This is the association of
measures of Henniart and Lemaire (*Changement de base et induction
automorphe pour GL_n en caractéristique non nulle*, Mém. Soc. Math. France
124, 2011, I.2.5, printed p. 17) in the chart's group. The Library's form for
general linear groups is `BaseChange.IsAssociatedMeasure`
(`Langlands/BaseChange/OrbitalIntegral.lean`), the measures through which
`AreConcordant` compares orbital integrals.

## The six parts at one element

Each part is a predicate at one element `gamma` of `G(ℚ_p)`. Here an
element `x` of `G(ℚ_p)` lies in the stable class of `gamma` when
`IsStablyConjugate gamma x`, and an element `delta` of `G(L)` lies in the
norm fibre of `gamma` when `D.IsNormOf gamma delta`, that is, when the
ordered norm of `delta` is conjugate to `gamma` in the geometric group.

1. `StableClassIsConjugacyClassAt gamma`: any two elements of the stable
   class of `gamma` are conjugate in `G(ℚ_p)`.
2. `NormFibreIsTwistedClassAt D gamma`: any two elements of the norm fibre of
   `gamma` are twisted conjugate in `G(L)`.
3. `CentralizerSplitRanksAgreeAt D gamma`: for `x` in the stable class,
   `delta` in the norm fibre, a centralizer model `IF` of `x` and a twisted
   centralizer model `IU` of `delta` (`CentralizerModel`,
   `KottwitzOrbitalCentralizer.lean`), the group schemes `IF.group` and
   `IU.group` have the same split rank (`GroupScheme.splitRank`).
4. `TangentHaarNormAssociatedAt D gamma`: for a tangent volume `V` at `gamma`
   (`CentralizerTangentVolume`), `x` in the stable class and `delta` in the
   norm fibre, Haar measures `mx` on the centralizer of `x` and `md` on the
   twisted centralizer of `delta` that `V` normalizes
   (`V.AssociatedOrdinaryHaar x mx` and `V.AssociatedTwistedHaar D delta md`)
   are norm associated: `IsNormAssociatedHaar D x delta mx md`.
5. `RegularOrbitalIdentityAt B gamma`: for `x` in the stable class, `delta`
   in the norm fibre, right invariant Haar measures `mF` on `G(ℚ_p)` and `mU`
   on `G(L)` that give the hyperspecial levels `c.level` and
   `D.extensionSubgroup` volume one, right invariant Haar measures `mx` and
   `md` on the two centralizers that are norm associated, and quotient
   measures `nx` and `nd` compatible with them (`IsCompatible`), the orbital
   integrand of `f` at `x` is integrable for `nx`, the twisted orbital
   integrand of `φ` at `delta` is integrable for `nd`, and the orbital
   integral of `f` at `x` equals the twisted orbital integral of `φ` at
   `delta`.
6. `RegularOrbitalVanishingAt B gamma`: if no element of `G(L)` lies in the
   norm fibre of `gamma`, then for `x` in the stable class, a right invariant
   Haar measure on `G(ℚ_p)` giving `c.level` volume one, a right invariant
   Haar measure on the centralizer of `x` and a compatible quotient measure,
   the orbital integrand of `f` at `x` is integrable and the orbital integral
   of `f` at `x` is `0`.

## Assembly at one element

`stableOrbitalMatchingAt_of_parts` proves `StableOrbitalMatchingAt B gamma`
from the six parts at `gamma`. The proof does not use that `gamma` is
semisimple.

- *Representatives.* By Part 1 the stable class of `gamma` is one conjugacy
  class, so `gamma` alone represents it. If the norm fibre has an element
  `delta`, then by Part 2 `delta` alone represents its twisted classes;
  otherwise the empty family does.
- *Given representatives.* For any families `rF` and `rU` of representatives,
  Parts 1 and 2 and `subsingleton_of_forall` show that each has at most one
  member. `rF` has a member, the representative of the class of `gamma`.
- *A norm.* If the norm fibre is not empty, `rU` has one member. For the
  members `x` of `rF` and `delta` of `rU`, the centralizer measures that the
  identity supplies are normalized by the same tangent volume `V`, so they
  are norm associated by Part 4. Part 5 then gives the integrability and the
  equality of the orbital integrals. Each signed sum has one term, and the two
  signs `centralizerSign Q (IF _).group _` and `centralizerSign Q (IU _).group _`
  are equal because by Part 3 the split ranks are equal. The vanishing clause
  holds because its hypothesis is false.
- *No norm.* If the norm fibre is empty, `rU` is empty, so the twisted signed
  sum is `0`. Part 6 gives the integrability on the ordinary side and the
  vanishing of the one orbital integral, so the ordinary signed sum is `0`
  too.

## The six global statements

Each global statement quantifies over the data of
`SplitChartRegularStableOrbitalMatchingStatement`: fields `E` and `K`, the
algebra `A` with its involution `σ`, the size `n`, a prime `p` with
`IsSplitAbovePrime E K p`, a chart `c`, an embedding `θ`, a CM section `Φ`
with `hΦ`, a Hodge function `nfun`, a Frobenius power `j`, a test datum `D`
and a spherical base change `B`. It assumes
`IsUnramifiedAt (rationalPrimePlace p) K` and `0 < j`, and asserts the
corresponding part at every `gamma` with `IsRegularSemisimple D.geometric
gamma`. The universe parameters are those of
`SplitChartRegularStableOrbitalMatchingStatement`.

| Statement | Part at `gamma` |
| --- | --- |
| `SplitChartRegularStableClassStatement` | `StableClassIsConjugacyClassAt gamma` |
| `SplitChartRegularNormFibreStatement` | `NormFibreIsTwistedClassAt D gamma` |
| `SplitChartRegularSplitRankStatement` | `CentralizerSplitRanksAgreeAt D gamma` |
| `SplitChartRegularTangentHaarStatement` | `TangentHaarNormAssociatedAt D gamma` |
| `SplitChartRegularOrbitalIdentityStatement` | `RegularOrbitalIdentityAt B gamma` |
| `SplitChartRegularOrbitalVanishingStatement` | `RegularOrbitalVanishingAt B gamma` |

`splitChartRegularStableOrbitalMatching_of_parts` proves
`SplitChartRegularStableOrbitalMatchingStatement` from the six statements, in
the same universes, by applying `stableOrbitalMatchingAt_of_parts` to the six
parts at each regular semisimple `gamma`.

## Mathematical content of the parts

Over `ℚ̄_p` the group of the chart is a product of the similitude factor
`GL_1` and copies of `GL_n`. At a prime where every place `v` of `E` above `p`
splits in `K`, the same holds over every `ℚ_p`-algebra `S`: `G(S)` is
`S^×` times the product over `v` of `GL_n(E_v ⊗_{ℚ_p} S)`. The parts are the
facts about general linear groups behind the identity at regular semisimple
elements in Kottwitz, [*On the λ-adic representations associated to some
simple Shimura varieties*, Invent. Math. 108 (1992), §5, pp. 662–663](https://doi.org/10.1007/BF02100620).

- Part 1: for general linear groups, two regular semisimple elements with the
  same characteristic polynomial are conjugate over the base field, so stable
  conjugacy is conjugacy.
- Part 2: the norm map is injective on twisted conjugacy classes (Arthur and
  Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies 120, 1989, Chapter 1, Lemma 1.1 (ii),
  printed pp. 3–4). On the factor `GL_1` this is Hilbert's Theorem 90.
- Part 3: if `y⁻¹ N(delta) y = x` with `y` in `G(L)`, then
  `z = y⁻¹ delta σ(y)` lies in the centralizer of `x`, a torus `T`, and
  conjugation by `y` identifies the twisted centralizer of `delta` with `T`
  over every `ℚ_p`-algebra. Isomorphic group schemes have the same split
  rank, so the Kottwitz signs of the two centralizers agree. (Since a torus
  has no inner forms other than itself, both signs are in fact `1`.)
- Part 4: the same conjugation by `y` carries the twisted Cayley boxes of a
  tangent basis to the ordinary Cayley boxes of a tangent basis of `T`. The
  two bases differ by a matrix of determinant one, because both are carried
  by determinant-one matrices to the basis of `V` and the conjugation by an
  element of a torus acts trivially on its Lie algebra. So the two normalized
  Haar measures correspond.
- Parts 5 and 6: these are the base change fundamental lemma for `GL_n`
  (`fundamentalLemma`, `Langlands/BaseChange/FundamentalLemma.lean`, in the
  form `AreConcordant` with its vanishing clause `VanishesOffNorms`), applied
  factor by factor. On each factor, `E_v ⊗_{ℚ_p} L` is a product of
  unramified fields permuted by Frobenius, and the twisted orbital integrals
  reduce to one field (Arthur and Clozel, Chapter 1, §5, printed pp. 48–49;
  Henniart and Lemaire, I.2.6, printed p. 18). The integrability
  holds because regular semisimple orbits are closed and the functions are
  compactly supported and locally constant.
