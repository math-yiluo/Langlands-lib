# Exceptional places in stabilization

`Langlands.Stabilization.Conventions.ExceptionalPlacesStatement` compares the
places omitted from the unramified calculations. Write $F$ for the number
field. Its places are the disjoint sum of `NumberField.InfinitePlace F` and
`Global.FinitePlace F`. For a test $P$ at finite places, `exceptional P`
includes every infinite place and exactly those finite places where $P$ fails.

## Local data

For an affine group scheme $G$, `atFinite` forms the base change to $F_v$.
The intended application is to connected reductive groups. Use the following
tests at a finite place.

* $U$ is `groupUnramified`, quasi-split with a split maximal torus after
  extension to the inertia fixed field.
* `CentralData` supplies a torus $Z$ embedded as a closed central subgroup
  and continuous characters $\chi_v$ of $Z(F_v)$. Write $T$ for splitting of
  $Z$ over the inertia fixed field (`splitAt`), and $X$ for triviality of
  $\chi_v$ on all compact subgroups (`characterGood`). The latter expresses
  the usual maximal compact test for a local torus. Inverting the characters
  preserves this condition.
* `TwistingData` uses an action $\delta$ in a rational chart of the twisted
  space. Where $U$ holds, it supplies a residue matrix L-group and a local
  Weil cocycle for its pulled-back action. The test $E$ (`extra`) requires
  the class to come by inflation from the residue Galois group, a twisted
  hyperspecial subspace for the base change of $\delta$, and both inequalities
  $$p_v>5,\qquad p_v>N(G)[F_v:\mathbb Q_{p_v}]+1.$$
  Here `mwLargePrime` takes the split rank over the algebraic closure and
  the dimension of the Lie algebra. `PrimeBounds` describes $N$ in terms of
  Euler's totient function. `Hyperspecial` and `ResidueInflation` give the
  geometric and cohomological tests.

The comparison takes the finite local components as input. Applications
supply the actual localizations, with the appropriate dual groups. The
statement imposes no globalization or automorphy assertion on these families.

## The comparison

Arthur's `arthurRam` is `exceptional` for $U\land T\land X$.
Mœglin–Waldspurger's `mwRam` uses $U\land E$. In the setting of VI.1.15
(quasi-split, inner twist, extension by an induced central torus $C_1$),
apply `mwCentralRam` to the **extension group**, using $Z=C_1$ and the local
components of $\lambda_1$. This adds the failures of $X$ to its base set.
The two sides are compared on the same underlying group and central data.

Consequently MW alone excludes exactly the finite places satisfying
$U\land T\land X\land\neg E$, even after that central enlargement.
Arthur alone excludes those satisfying $U\land E\land(\neg T\lor\neg X)$.
Against the central enlargement this becomes $U\land E\land X\land\neg T$.
Both central conventions are invariant under inversion. For $\delta=1$ with
trivial local cocycles the MW central test off the exceptional set reduces to
$U$, existence of a `PinnedLevel`, the prime inequalities and $X$.

`allowed` means finite supersets. The statement characterizes these for
each base set by the tests outside $V$. Arthur's Corollary 8.2 also requires
$V_{\rm fund}(G)$ from Assumption 5.2, which specifies no numerical cutoff.
`arthurFundamentalSets` retains that parameter. `mwSystemRam` adds the places
where any of a finite set $B$ of rational values fails to be a unit, as in
VI.1.10. Take $B=\varnothing$ for the base convention. `commonPlaces` tests
all these requirements outside $V$, with infinity and $V_{\rm fund}$ in $V$.
It is equivalent to admissibility on both sides. If $V_{\rm fund}$ and both
base ramification sets are finite and $0\notin B$, the least such $V$ is
$$V_{\rm fund}\cup V_{\rm ram}^{\rm Arthur}\cup\mathrm{mwSystemRam}(D,B).$$
The finiteness hypotheses separate the comparison from spreading out global
data. The initial choice of integral models in VI.1.1 and conditions on a
larger auxiliary set $S$ for a test function are separate from `allowed`.

## Sources

* Arthur, *A stable trace formula I*, retained `arthur-stable-trace-formula-I`,
  SHA-256 `16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`,
  pp. 13, 24, 30, Assumption 5.2 p. 71 and Corollary 8.2 p. 108 in the retained text.
* Mœglin–Waldspurger, `moeglin-waldspurger-2016-twisted-stabilization-1`,
  SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
  I.1.5 pp. 8–9 and I.6.1 pp. 156–157.
* Mœglin–Waldspurger, `moeglin-waldspurger-2016-twisted-stabilization-2`,
  SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
  VI.1.1 p. 592, VI.1.10 (1)–(3) pp. 604–605, VI.1.15 p. 613 and VII.2.1 p. 774.
* Waldspurger, `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
  `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`,
  §4.3 p. 48, definition of $N$ and (3).
