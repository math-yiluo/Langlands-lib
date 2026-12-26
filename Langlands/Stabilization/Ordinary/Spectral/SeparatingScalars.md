# Separating scalar actions on a set of full measure

For the coefficient comparison in Arthur, *A stable trace formula I*,
§10, pp. 144–146, Proposition 10.7, `ScalarLocalization` constructs
test approximations using a generating family of regions and countably
many detecting tests. This module derives those inputs from point
separation. The parameter space allows for the multiple presentations
of a spectral label in the inducing measures of §3, pp. 45–46.

Let $V_x$ be the linear test transform and $\mu$ a measure on the
label space $X$. `Scalar` consists of a measurable, essentially
bounded real function acting on the transforms in the sense of
`Acts`. Its positive locus and all measurable modifications of that
locus on null sets belong to `Scalar.regions`. Subtracting a real
constant gives another such scalar. Thus all upper level sets belong
to the family, and the scalar itself is measurable for the generated
sigma algebra.

## Countable selection

`Separation` uses a map $p:Y\to X$ from a second-countable space
whose range contains a measurable conull set $s$. Every label in
$s$ must be detected by a test whose transform pulls back to a
continuous function on $Y$. Every pair of distinct labels in $s$
must be separated by a scalar with continuous pullback.

The interiors of the nonvanishing sets of the pulled-back transforms
cover $p^{-1}(s)$. Similarly, in $Y\times Y$ the interiors of the
sets where two values of the same scalar differ cover the pairs that
map to distinct labels in $s$. Both spaces are hereditarily Lindelöf.
Taking countable subcovers proves `detecting` and `separating`. The
argument requires no choice of unique parameters for the labels.

## Generating the measurable sets

Assume $X$ is standard Borel. The countably many selected scalars
give a measurable map $q$ to a countable product of real lines which
is injective on $s$. For each measurable set $u$, the Lusin–Souslin
theorem gives measurability of $q(u\cap s)$. Consequently
$$
u=(s\cap q^{-1}(q(u\cap s)))\cup(u\setminus s)
$$
belongs to the generated sigma algebra. Indeed $s$ and the measurable
null set $u\setminus s$ already belong to the family by using the
constant one and zero multipliers. `Separation.generators` combines
this argument with countable detection. Its localization consequence
uses the bounded polynomial cutoffs of `ScalarLocalization`. The
pointwise detection and separation hypotheses are still required.
