# Constructing the geometric traces by induction

`ordinaryTraceInduction` proves `OrdinaryTraceInductionStatement`. Fix an
ordinary coefficient solution with compatible levels, a set $P$ of settings
closed under passage to the proper auxiliary groups, and trace data $R$ on
$P$. Under `OrdinaryFamily.Inputs` and `R.Inputs` there is a unique family
of full geometric traces satisfying `R.Solves`. Every such family satisfies
`R.Expansions`.

The single step `ordinaryLeviExpansion` gives the trace equations (10.1)–(10.2),
the endoscopic expansion (10.3) and, in the quasi-split case, the residual
expansion (10.4). These are the formulas in James Arthur, *A stable trace
formula I. General expansions* (`arthur-stable-trace-formula-I`), §10,
Theorem 10.1 and its setting, pp. 130–136. The Weyl factor in (10.3) is
$|W_0^M|/|W_0^G|$ as in the calculation on pp. 135–136. The induction
below explains how the hypotheses on the smaller traces follow from the
data on the family.

## Stability and the induction step

Suppose the expansions hold at a quasi-split setting. Under `StableLocal`,
the last clause of `TraceExpansions` gives the identity-datum formula
(10.5) of the remark on p. 132 and vanishing of its left side on stably
null tests. Thus for every such test $f$,

$$
S^G(f) = S^G_{\mathrm{orb}}(f).
$$

The orbital test subspace is the whole test space. Consequently the full
residual kills the stably null subspace exactly when its orbital part does.
This gives the stability criterion under the stated local hypothesis.

At a setting $i$, take a trace $B_e$ at each immediate auxiliary setting
$j=R.\mathrm{next}(i,e)$, with a witness to its expansions. Each such $j$
is quasi-split. Apply the criterion there with `localBelow` and the orbital
stability supplied by `R.Inputs`. This gives `B.Stable`, so the full
residuals descend to the stable quotients. For each test $f$ use the
matching tests $g_e$ in `Rows` at $i$. Formula (10.4) at $j$, evaluated on
$g_e$, supplies `AuxiliaryRows.expansion` with precisely the weighted rows
of $R.X(j)$. The remaining row identifications come from `Rows`. Together
with the inner Levi, invariant expansion and support hypotheses, these
give `TraceInputs` at $i$.

## One family on all settings

Use `inductionRank`, twice the derived dimension plus one for a group that
is not quasi-split. The strict decrease from `ordinaryLevels` includes the
passage to a quasi-split group of equal derived dimension. At $i$ the
recursive value is a trace together with a proof that `TraceExpansions`
holds for *some* lower family. That existential witness suffices for the
preceding step, which uses only the residual and its expansion at each
immediate auxiliary setting.

Given the recursive values of smaller rank, restrict their traces to the
immediate auxiliary settings and apply `ordinaryLeviExpansion`. Choose the
resulting trace, retaining both `Step` and `TraceExpansions` for this
specific restriction. The equation `WellFounded.fix_eq` identifies that
restriction with `R.below T i` for the resulting family $T$. Thus the
trace equations and expansions hold with the same lower traces even when
several settings lead to the same auxiliary setting. Applying the step
and the stability criterion again gives all clauses of `R.Expansions T`.

For uniqueness compare $T$ with any solution $T'$ of the trace equations.
Induction on the same rank identifies their restrictions at $i$. The
common lower traces have stable full residuals by `R.Expansions T`.
Hence `ordinaryTrace` gives uniqueness for `Step` alone, so $T'(i)=T(i)$
without assuming expansions for $T'$. Function extensionality identifies
the two families and transports the expansions to $T'$.
