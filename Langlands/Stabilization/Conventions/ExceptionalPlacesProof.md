# Comparing the exceptional sets

`Langlands.Stabilization.Conventions.exceptionalPlaces` proves
`ExceptionalPlacesStatement`. The sources and the interpretations of the
local tests are in [ExceptionalPlaces](ExceptionalPlaces.md). The proof is
propositional bookkeeping over the tests at each place, together with three
results of the Library: `mwNumericalExceptions_finite` from
[PrimeBoundsProof](PrimeBoundsProof.md), `residueInflation` from
[ResidueInflationProof](ResidueInflationProof.md) and `hyperspecial` from
[HyperspecialProof](HyperspecialProof.md).

## The four differences

For each difference, extensionality reduces the calculation to a single
place. An infinite place belongs to every `exceptional` set, so it lies in
neither difference. At a finite place, unfolding `arthurRam`, `mwRam` and
`mwCentralRam` and using propositional logic (`simp`, then `tauto`) isolates
the failed tests on one side under all the good tests on the other. For
instance, a finite place lies in `mwRam D` but not in `arthurRam C` exactly
when $U\land T\land X$ holds and $U\land E$ fails, that is, when
$U\land T\land X\land\neg E$ holds. The central enlargement adds only places
where $X$ fails, and these already lie in `arthurRam C`; this gives the fourth
equality and the third set $U\land E\land X\land\neg T$.

## Inversion of the central character

`CentralData.characterGood_inverse` uses $x^{-1}=1\iff x=1$ in $\mathbb C^\times$
at every element of every compact subgroup. `CentralData.inverse` changes only
the characters, so `splitAt` is unchanged by definition. Rewriting with the
character equivalence therefore identifies `arthurRam C.inverse` with
`arthurRam C`, and, after the pointwise equivalence is turned into an equality
of predicates, `mwCentralRam C.inverse D` with `mwCentralRam C D`.

## Admissible sets

`exceptional_subset_iff` turns containment of an exceptional set into
inclusion of all infinite places and the positive test at each finite place
outside the proposed set. Since `allowed R` consists of the finite supersets of
$R$, this gives the characterizations of `allowed (arthurRam C)` and
`allowed (mwRam D)`. Applying it to the individual parts of the two unions in
`arthurFundamentalSets` and `mwSystemRam`, and collecting the tests at each
omitted place, gives `commonPlaces_iff` in both directions.

## The least common enlargement

`mwSystemRam_finite` bounds the system enlargement by the base MW set and
the image of `mwNumericalExceptions` in the finite summand. A finite place in
the added part has a value $b\in B$ that is not a unit there, so it lies in
`mwNumericalExceptions`, which `mwNumericalExceptions_finite` shows finite
because $0\notin B$. Thus the union in `commonPlaces_least` is finite under
the finiteness of $V_{\rm fund}$, `arthurRam C` and `mwRam D`. The equivalence
`commonPlaces_iff` gives membership of this union, and conversely shows that
every set satisfying `commonPlaces` contains $V_{\rm fund}$, `arthurRam C`
and `mwSystemRam D B`.

## The ordinary specialization

`ordinary_mwCentralRam` assumes $\delta$ is the identity and every local
cocycle is trivial. Infinite places lie in both sets. At a finite place the
class test holds because the second part of `residueInflation` gives
`classUnramified L 1` for every residue L-group. Functoriality of base change
on the identity isomorphism makes `TwistingData.actionAt` the identity, and the
third part of `hyperspecial` identifies `mwHyperspecial` of the identity with
the existence of a `PinnedLevel`. Substitution leaves precisely the group,
level, prime and character tests.
