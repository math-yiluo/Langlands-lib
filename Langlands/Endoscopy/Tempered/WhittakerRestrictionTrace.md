# Counting generic copies in the restricted trace

`Langlands.Endoscopy.Tempered.whittakerRestrictionTrace` proves
[`WhittakerRestrictionTraceStatement`](WhittakerRestrictionTraceStatement.md).
Let $H$ be the given open subgroup of $G$ of nonzero index $m$. Write
$S_b=R_b|_H$ and let $Z_b$ denote $T_b$ viewed as an intertwiner of
$S_b$. For each occurrence $a=(b,k)$ in `Occ D`, write $\pi_a$ for the
irreducible summand of $S_b$, $i_a$ for its inclusion, $p_a$ for its
projection and $\Theta_a$ for its character. Distinct occurrences can
have equivalent representations.

## The action and the number of generic occurrences

Since $N\le H$, `ResidualCount.restrict` identifies the
$(N,\xi)$-functionals on $R_b$ with the $(U,\chi)$-functionals on $S_b$
by keeping the same linear form. Here $U$ is the copy of $N$ in $H$ and
$\chi$ is the transported character. The hypothesis on $T_b$ therefore
says that every functional on $S_b$ of this kind is fixed under
precomposition by $Z_b$. By `fixesGeneric_of_all` this gives
`FixesGeneric`, namely $Z_b i_a=i_a$ on each generic copy.

Write $W$ for the space of functionals on the subgroup. In
`WhittakerRestriction.count`, `PinnedTrace.decompose` identifies $W(S_b)$
with $\prod_k W(\pi_{(b,k)})$ via restriction along the inclusions. Its
inverse sums the pullbacks along the projections. By `Outer.AtMostOne`
each factor is zero or a line, hence finite dimensional with dimension
equal to the generic indicator $g_a$. Taking dimensions of these finite
products and using the rank hypothesis on the whole family gives

$$
\sum_{a\in\mathrm{Occ}(D)}g_a
 = \sum_b \dim W(S_b)
 = \sum_b \dim \operatorname{Hom}_N(R_b,\xi) = m.
$$

## Diagonal coefficients and the trace

Schur's lemma for the admissible irreducible $\pi_a$ gives a scalar
$c_a$ with $p_a Z_b i_a=c_a\,\mathrm{id}$. On a generic copy, fixation
and $p_a i_a=\mathrm{id}$ show that this map fixes every vector.
Evaluating on a nonzero vector gives $c_a=1$. Consequently the generic
part of the normalized coefficient sum is
$\sum_{a:g_a=1} c_a/m=m/m=1$, using $m\ne 0$ in $\mathbb C$.

For a Schwartz–Bruhat test $f$ on $H$, write $\widetilde f$ for
`cosetTest H hH 1 f`, its extension by zero. With $\nu$ the restriction
of $\mu$, `cosetRestriction` inserts $R_b(1)$ to the right of $T_b$.
This is the identity, so summing gives the exact equality

$$
\sum_b \operatorname{tr}(R_b(\widetilde f)T_b)
 =\sum_b \operatorname{tr}(S_b(f)Z_b).
$$

For fixed $b$, the integrated operator $S_b(f)$ has finite rank by
admissibility. In `WhittakerRestriction.expansion`, set $F=S_b(f)Z_b$
and write $F=\sum_{a=(b,k)}i_a(p_a F)$ by completeness of the splitting.
Since $p_a F$ has finite rank, `FiniteRankEnd.trace_comp_of_hasNoetherianRange`
gives $\operatorname{tr}(i_a(p_a F))=\operatorname{tr}((p_a F)i_a)$,
even when the ambient and summand spaces lie in different Lean universes.
The projection intertwines the integrated actions, so

$$
(p_a F)i_a=\pi_a(f)p_a Z_b i_a=c_a\pi_a(f).
$$

Linearity of trace, summation over $b$ and division by $m$ now yield

$$
\frac1m\sum_b \operatorname{tr}(R_b(\widetilde f)T_b)
 = \sum_{a\in\mathrm{Occ}(D)} \frac{c_a}{m}\,\Theta_a(f).
$$

## One test for all occurrences

`WhittakerRestriction.indicator` chooses one representative of each
equivalence class of occurrences. These representatives are pairwise
inequivalent, so `exists_twistedDistribution_test_values` with the
identity automorphism and identity operators produces one test giving
$g_a$ on their ordinary characters. An equivalence induces inverse maps
on the two spaces of functionals by precomposition, hence preserves
$g_a$. It also preserves distribution characters by
`Character.distribution_eq_of_equivariant`. Thus $\Theta_a(f)=g_a$ for
**every** occurrence. Substitution in the expansion gives normalized
trace one, with every repeated generic copy contributing $1/m$.

## Relation to the source

The factor $1/m$ is the source normalization in Remark D.2.2 of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, p. 182
(`agikms-2410-13504-v3-pdf`). Appendix D.4, pp. 188–189, uses the trace
on a multiplicity space as a character coefficient. Here its diagonal
entries are kept separately. The calculation assumes the splittings,
Whittaker invariance, the rank sum and the bound on each summand. The
interpolating test detects the generic coefficient in this finite family.
The stable comparison and transfer of nilpotent orbital integrals lie
outside this statement.
