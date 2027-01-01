# Five exceptional subspaces outside prescribed elliptic types

`HasFiveExceptionalMembers` is a consequence of positive paired cancellation
at two distinct finite places $b,w$ for the prescribed centre. Take any two
sets $E,F$ of subspaces with `HasFiniteEllipticTypes` at $b,w$ respectively.
There must be members of the given family as follows.

| Member | Exact failures | Sets avoided | Common local model |
|---|---|---|---|
| $X$ | $b$ | $E$ | |
| $Y$ | $w$ | $F$ | |
| $K_1$ | $b,w$ | $E,F$ | with $Y$ at $w$ |
| $K_2$ | $b,w$ | $E,F$ | with $X$ at $b$ |
| $K_3$ | $b,w$ | $E,F$ | with $K_1$ at $b$ |

The three double failures must be pairwise distinct. For $b\ne w$ the
other distinctions follow from the exact failure sets. Each failure
includes a nonvanishing elliptic star value as in `HasExactExceptions`.
Membership in $E$ or $F$ can cover arbitrarily many subspaces of the same
elliptic type. The choices of witnesses may depend on these sets.

`HasPositivePairedCancellation.five` assumes a finite quotient measure,
unitary central character, finite character lifts and auxiliary discrete
series witnesses at $b,w$. At each place take as reference a single
failure at the other. `HasFiniteEllipticTypes.avoiding_lift` restricts the
list there to failures with the prescribed centre, then applies `avoiding`
with the local target model. This gives a supported test that detects the
reference and annihilates the listed failures.

The two tests and separation of the isotypic characters now give the indices
of `HasKPPositivePairedTrace.three_doubles`. The opposite signs of the real
parts of the trace ratios distinguish the three double subspaces even if
some indices represent repeated copies. All the needed traces are nonzero,
so avoidance holds and `star_of_isotypic_test` supplies the star values.
Finally `shareLocalType_of_character_eq` realizes each nonzero common
character by irreducible admissible models. Character separation makes
the models equivalent, giving a common model for the indicated pair.
