# Finite lists at each level suffice for adelic summation

`adelicLevelSum` proves `AdelicLevelSumStatement`, an auxiliary result for
the sums over unramified data in Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, volume II, X.5.8–X.5.9, pp. 1216–1218. The
semi-finiteness conditions (i)–(v) of X.5.3 are those recorded in
`AdelicSpectrum.IsSemiFinite`: `hermitian`, `real_bound`, `finite_labels`,
`finite_at_label`, and for (v) `finite_at_types` with `absolute`.

## The finite list at a level

For $V\supseteq\mathrm{ram}$, the second and third hypotheses of the
statement combine to one implication: if $a_j(i)\neq 0$ and $\pi_i$ is
unramified outside $V$, then $r_j\subseteq V$, hence $j\in E(V)$. A nonzero
coefficient of `weightedFamily z a` at $i$ requires $a_j(i)\neq 0$ for some
$j$, since otherwise every term of the defining series vanishes.

## Each summand at the original lower bound

`AdelicSpectrum.of_atRam` passes from semi-finiteness for `S.atRam W` to
semi-finiteness for `S`, assuming that a constituent with nonzero coefficient
unramified outside some $V\supseteq\mathrm{ram}$ forces $W\subseteq V$. Both
spectra have the same representations, so the projections `part` agree.
The conditions `hermitian`, `real_bound`, `finite_at_types` and `absolute`
do not involve the lower bound and are copied. For (iii) and (iv) at
$V\supseteq\mathrm{ram}$: if $W\subseteq V$, then
$V\supseteq\mathrm{ram}\cup W$ and the condition for `S.atRam W` applies.
Otherwise the sets are empty. A nonzero entry of a projection at
$(\nu,c^V)$ is a constituent with nonzero coefficient and with the
spherical label $c^V$, hence unramified outside $V$, and the assumption
would force $W\subseteq V$. With $W=r_j$ this gives the first conclusion.

## Semi-finiteness of the weighted family

Conditions (i) and (ii) follow from the witness $j$ of a nonzero
coefficient, (ii) by the uniform bound of the fourth hypothesis. For (iii)
and (iv) at $V\supseteq\mathrm{ram}$ each element of the set for the
weighted family lies in the corresponding set for some $a_j$ with
$j\in E(V)$, because the constituent carries a spherical label outside
$V$. These sets are finite unions over $E(V)$.

For `finite_at_types` at fixed $\nu$ and global types $T$,
`adelicTypeLevel` gives one level $V\supseteq\mathrm{ram}$ such that every
representation with nonzero trace on some test of the types $T$ is
unramified outside $V$. The visible set of the weighted family then lies
in the union of the visible sets of the $a_j$ with $j\in E(V)$.

For `absolute` at a test $f$, `adelicUnitTest`, applied to the levels
`K.L` with the compactness supplied by `AdelicLevels.compact_outside`,
gives $V\supseteq\mathrm{ram}$ such that $f$ has units outside $V$. The
summability proved below in $\mathbb C$ then gives summability of norms by
`Summable.norm` in finite dimension.

## Projections

On the projection with label $(\nu,c^V)$ the spherical label already makes
$\pi_i$ unramified outside $V$. The series defining the weighted
coefficient therefore reduces pointwise to the finite sum over $E(V)$.

## Traces on tests with outside units

Let $f$ have units outside $V\supseteq\mathrm{ram}$. If the twisted
character of $\pi_i$ at $f$ is nonzero, the integrated operator at $f$ is
nonzero by `AdelicOmegaRep.character_of_integrated_smul`, and
`AdelicOmegaRep.unramified_of_integrated_ne_zero` makes $\pi_i$
unramified outside $V$. Thus for $j\notin E(V)$ every term of every series
`traceAt` of $a_j$ at $f$ vanishes, and so does `trace`.

`adelicTestTypes` gives global types $T$ containing $f$. By
`finite_at_types` of each summand, the series `traceAt` of $a_j$ at $\nu$
has finite support. Adding these series over $E(V)$ with weights $z_j$
gives the series of the weighted family term by term, which proves the
formula for each `traceAt`. Each outer series over $\nu$ is absolutely
summable by `absolute` for $a_j$. Adding these over $E(V)$ in the same way
gives the outer series of the weighted family with the stated sum, hence
the formula for `trace`.
