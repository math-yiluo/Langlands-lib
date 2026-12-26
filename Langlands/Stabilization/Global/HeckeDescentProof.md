# Descent of level expansions to Hecke classes

`Langlands.Stabilization.Global.heckeDescent` proves
`HeckeDescentStatement` from `HeckeLevelsStatement`. This is the
passage from (3.3.3) to the regrouping (3.3.4) of Arthur,
*The Endoscopic Classification of Representations*, §3.3, pp. 138–140,
including uniqueness of the components.

## Comparison at two levels

Take two expansions $P,Q$ of the same distribution $I$. Suppose $S$
is admissible for $P$, $T$ is admissible for $Q$ and $S\subseteq T$.
Each double coset outside $T$ is available outside $S$ with exactly the
same representatives. Pulling a spherical test back word by word
therefore preserves convolution on the underlying adelic function.
Its transform on a family at $S$ equals the original transform on the
restricted family at $T$.

Represent one function by $f$ at $S$ and $g$ at $T$. To compare a
coefficient at $c$ in the larger level, use `ExpandsAt.project` from
the module `HeckeInterpolation` for $Q$ and $g$ with the identity map and the extra finite set given by
the restricted support of $P_S(f)$. The resulting convolution has
distribution value $Q_T(g)(c)$. Evaluating $I$ by $P$ on the pullback
of the same convolution gives precisely the sum of $P_S(f)(a)$ over
families $a$ restricting to $c$. The eigenrelation keeps the new
support inside the original finite support, so all summands are
controlled by the chosen transform.

This proves `ExpandsAt.map_restrict_eq`. Taking the same expansion
gives coherence, and taking the same level gives uniqueness there.

## A linear expansion on all tests

Restriction preserves `classOf` by the definition of eventual equality.
Composing the two pushforwards now shows that the class sum is unchanged
under enlargement. For any two levels representing the same test, the
union is a common enlargement by monotonicity from `HeckeLevelsStatement`.
Thus the class sum is independent of the choice of level.

Every test has a Hecke bound, which supplies an admissible level by
`HeckeLevelsStatement`. Choose such a level for each test and take
the class sum there. Additivity follows by computing both summands
and their sum at a common enlargement. Scalar multiplication can be
checked at the level of the unscaled test. This defines the required
linear map, and the grouping property at the chosen levels determines
it uniquely.

The pushforward preserves the total by additivity. For a fixed Hecke
bound, choose a single admissible level that contains every test of
that bound. The image of the finite support bound at that level bounds
the class support. Finally each nonzero class coefficient comes from
some family in the level support. Under `AutomorphicAt` this family
witnesses membership in `CAut`, proving `AutomorphicSupport`.
