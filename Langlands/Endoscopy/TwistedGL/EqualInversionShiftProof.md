# Parameter shifts constant on inverted pairs: proof

`equalInversionShift` proves `EqualInversionShiftStatement`, the compact model
calculation isolated from the tempered continuation in AGIKMS, Theorem 3.4.2,
pp. 70–71. Let $\sigma$ be a permutation of tempered irreducible admissible
blocks $\pi$, and let $s$ be a parameter with $s_i = s_j$ on every inverted
pair $(i,j)$ of $\sigma$. The statement asserts that both normalized values
$N(\sigma,\pi,0)$ and $N(\sigma,\pi,s)$ exist and are unique, and that
$N(\sigma,\pi,s)\,E_\pi(0,s) = E_{\sigma\pi}(\sigma 0,\sigma s)\,N(\sigma,\pi,0)$,
where $E$ is `extendParameterEquiv`.

## Existence and uniqueness

At a parameter $x$ that is constant on the inverted pairs, every inverted
pair has real difference $0$. So `temperedHolomorphy` gives a regular
normalized presentation at $x$, whose value is a normalized value. Any normalized
value equals it by `IsNormalizedValue.unique`. This is applied at $x = 0$ and
$x = s$.

## The identity in the compact model

`extendParameterEquiv` keeps the restriction to the maximal compact subgroup
fixed (`compactRestriction_extendParameterEquiv`), and `compactRestriction`
is injective (`compactRestriction_injective`). So it suffices that
$N(\sigma,\pi,s)$ and $N(\sigma,\pi,0)$ act by the same operator on
restrictions to the maximal compact subgroup. The file proves the following
more general statement, `normalizedValue_compactRestriction_eq_of_inversionDifferences`.

> Let $\pi$ be tempered irreducible admissible blocks, $\sigma$ a permutation,
> and $s, t$ parameters with $t_a - t_b = s_a - s_b$ and
> $\operatorname{Re}(s_a - s_b) \ge 0$ for every inverted pair $(a,b)$ of
> $\sigma$. Let $A$ and $R$ be the normalized values of $N(\sigma,\pi,\cdot)$
> at $t$ and at $s$. If $f \in I(\pi,t)$ and $g \in I(\pi,s)$ have the same
> restriction to the maximal compact subgroup, then so do $A f$ and $R g$.

The statement follows from this with $t = 0$: the differences on inverted pairs
are $0$ for both parameters.

The proof is by strong induction on the number of inversions of $\sigma$. The
blocks, the permutation and the parameters vary in the induction.

**Identity.** `normalizedValue_one_apply` shows that the normalized value of
$N(1,\pi,t)$ is the identity. The unnormalized presentation from
`unnormalizedPresentationExistence_proof` is a normalized presentation for
$\sigma = 1$, with no inversions and normalizing factor $1$. Its value is the
intertwining integral for the identity permutation, which is the identity
by `intertwiningIntegral_one_apply`.

**Adjacent exchange.** Let $\sigma = (i\,j)$ with $j = i+1$, and let
$t_i - t_j = s_i - s_j$. `adjacent_normalizedValue_compactRestriction_eq`
assumes that $N((i\,j),\pi,\cdot)$ is holomorphic at the slice point
`adjacentSlice i (adjacentDifference i j s)`. Take a regular normalized
presentation $P$ there. `adjacentSliceRestriction` restricts $P$ to the
one-variable slice. `adjacentNormalizedSlicePullback` pulls the restriction
back to a normalized presentation $P'$ on all parameters. The denominator of
$P'$ at $x$ is that of $P$ at the slice point of the difference $x_i - x_j$.
In the compact model, the value of $P'$ at $x$ is a function of
$x_i - x_j$ alone. Both $s$ and $t$ have the same difference, so $P'$ is regular
at both. By uniqueness of normalized values, $A$ and $R$ are the values of $P'$
at $t$ and $s$. They therefore act by the same operator on compact restrictions.
`adjacent_tempered_compactRestriction_eq` supplies the holomorphy for tempered
blocks with $\operatorname{Re}(s_i - s_j) \ge 0$. The slice point has the same
difference $s_i - s_j$ (`adjacentDifference_slice`), so `temperedHolomorphy`
applies to it.

**Induction step.** For $\sigma \ne 1$, `exists_adjacent_descent` gives an
adjacent descent: $j = i+1$ with $\sigma(j) < \sigma(i)$. Then $(i,j)$ is an
inversion of $\sigma$. Also $\sigma = \rho\,(i\,j)$, where $\rho = \sigma\,(i\,j)$
has one inversion fewer. Every inversion $(a,b)$ of $\rho$ gives the inversion
$((i\,j)a, (i\,j)b)$ of $\sigma$. So the permuted parameters $(i\,j)s$ and
$(i\,j)t$ satisfy the hypothesis for $\rho$ and the permuted blocks
$(i\,j)\pi$. The file proves these two combinatorial facts as private lemmas,
from `permutationInversionCount_mul_simpleReflection` and
`permutationInversions_mul_of_length_additive`. `temperedHolomorphy` gives
regular normalized presentations of $N((i\,j),\pi,\cdot)$ at $t$ and $s$. It
also gives them for $N(\rho,(i\,j)\pi,\cdot)$ at $(i\,j)t$ and $(i\,j)s$.
`exists_normalized_compose` composes these, using `normalizedCocycle`,
`unnormalizedPresentationExistence_proof` and `inversionPairFactorsExistence`.
This gives normalized presentations of $N(\sigma,\pi,\cdot)$, regular at $t$
and $s$, whose values are the composites. By uniqueness, $A$ and $R$ are these
composites. The adjacent case shows that the first factors send $f$ and $g$ to
functions with the same compact restriction. The induction hypothesis for
$\rho$ then gives the conclusion.

## Relation to the statement's explanation

The page of `EqualInversionShiftStatement` explains the identity as derived
from the tempered holomorphy criterion and from the dependence of a single
crossing on one difference of exponents. The proof follows that explanation
along a reduced decomposition. It replaces the hypothesis of equal exponents
on inverted pairs by the weaker one of equal differences with nonnegative real
part, which the permuted parameters of the shorter permutation $\rho$ inherit.
