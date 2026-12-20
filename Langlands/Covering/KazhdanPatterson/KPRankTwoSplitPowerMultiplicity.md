# Ordered roots of a regular split power class

Let $F$ be a field and $n$ a positive integer. For an ordered pair $s$ of
distinct units, `splitPowerClass n s` is the rational conjugacy class of
$\operatorname{diag}(s)^n$. `IsRegularSplitPower n` singles out classes
represented this way with distinct powered entries. The identification of
this condition with regular semisimplicity in `regular_splitPower_iff`
uses `kp_isRegularSemisimple_diagonalUnits_iff`.

`splitPowerFibre n c` consists of all such ordered pairs giving $c$, and
`splitPowerPairsOver n S` takes their union over a finite set $S$ of classes.
The two membership lemmas show that these descriptions are exact, including
empty fibres. When $F$ contains a primitive $n$-th root of unity,
`card_splitPowerFibre` gives $2n^2$ for each regular split power class.
Consequently `sum_splitPowerPairsOver` gives, for any complex class function $f$,

$$
\sum_{s\in\operatorname{splitPowerPairsOver}(n,S)} f([\operatorname{diag}(s)^n])
=2n^2\sum_{c\in S,\ \operatorname{IsRegularSplitPower}(n,c)} f(c).
$$

## Derivation

`splitPairClass_eq_iff` applied to the powered pair gives two possible
orderings. Their sets of roots are disjoint because the powered entries are
distinct. For a fixed ordering and one choice of roots, multiply independently
by an $n$-th root of unity in each coordinate. Cancellation proves injectivity,
and the coordinatewise ratios of any two choices give the inverse. The
primitive root hypothesis gives exactly $n$ possibilities per coordinate by
`IsPrimitiveRoot.card_rootsOfUnity`. Summing over the disjoint fibres yields
the formula.
