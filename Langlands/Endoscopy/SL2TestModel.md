# Smooth sections on the open chart of $\mathrm{SL}_2$

`Langlands.Endoscopy.SL2.testModel` proves `TestModelStatement` from
[SL2Model](SL2Model.md) over every nonarchimedean local field $F$, for every
continuous quasicharacter $\chi$ of $F^\times$ and every $s\in\mathbb C$.
It identifies the covariance and smoothness conditions and gives the unique
smooth section with prescribed Schwartz–Bruhat restriction to the chart.

The construction occurs on p. 58 of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §2.7, at the start of the proof of Proposition
2.7.3 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
There $\chi$ is unitary and $\widehat\varphi$ has compact support in
$F^\times$. The argument below needs neither restriction. The comparison
of the local coefficient with the gamma factor on pp. 58–59 is outside
this statement.

## Normalized covariance

Write $m(a)=\operatorname{diag}(a,a^{-1})$ and $n(t)$ for the upper
unipotent with upper right entry $t$. The character `weight` has value
$W(a)=\chi(a)|a|^{s+1}$. The norm in `Plancherel.fieldNormUnits` is the
residue-normalized absolute value. Its positivity on units identifies
`Shahidi.complexPower` with the exponential of the exponent times the real
logarithm used in `TateRecovery.absPower`. By `Shahidi.complexPower_add`,
the factor at exponent $1$ supplies exactly `halfModulus`. Hence the twist
of `inducing χ s` acts at $p\in B$ by $W(a)$, where $a$ is its first
diagonal entry.

A vector of `Sections χ s` gives both this covariance and an open subgroup
fixing the function by right translation. Conversely
`Induction.smoothFunctionOf` builds the vector from those two properties.
Since $p=m(a)n(a^{-1}p_{12})$ in one-based indices, `isSection_iff` obtains
precisely the law

$$
f(m(a)n(t)g)=W(a)f(g)
$$

along with the single open right stabilizer condition.

## Restriction and smoothness

Put $u(b)=\left(\begin{smallmatrix}0&-1\\1&b\end{smallmatrix}\right)$,
the matrix of `chart b`. If $g$ has bottom row $(c,d)$ with $c\ne0$,
then $g u(c^{-1}d)^{-1}$ has bottom row $(0,c)$. This gives `chart_factor`.
Conversely $p u(b)$ has bottom row $(a^{-1},a^{-1}b)$, so the explicit
formula for $T=$ `test χ s φ` gives $T(pu(b))=W(a)\varphi(b)$.
Taking $p=1$ proves `test_chart`. Multiplicativity gives covariance on
the open cell. Upper triangular left multiplication preserves the locus
$c=0$, where $T$ vanishes.

The locally compact, totally disconnected unit group admits a basis of
open subgroups at $1$ by `LocallyProfiniteProof.vanDantzig`. Thus
`RankinSelberg.isLocallyConstant_of_continuous_complex_character` applies to
$\chi$. Local constancy of `Plancherel.fieldNormUnits` gives the same
property for $W$. Since $F^\times$ embeds openly in $F$, near $u(b)$
the entry $c$ is a unit with $W(c^{-1})=1$, and $c^{-1}d$ is close enough
to $b$ that $\varphi(c^{-1}d)=\varphi(b)$.

Near each $(1,b)$ we therefore have $T(u(y)k)=\varphi(y)$ for $(k,y)$
in that neighborhood. `IsCompact.eventually_forall_of_forall_eventually`
applied to the compact topological support of $\varphi$ gives a single
identity neighborhood $U$ on which this holds for every $y$ in the support.
Every $g$ with $T(g)\ne0$ factors as $pu(y)$ for such a $y$, so covariance
gives $T(gk)=T(g)$ for $k\in U$. For $k\in U\cap U^{-1}$ the same equality
holds if $T(gk)\ne0$, by applying the preceding argument at $gk$ with
$k^{-1}$. The case of two zero values is immediate. Thus
`Induction.rightFunctionStabilizer` contains an identity neighborhood and
is open. This proves `test_isSection`, including smoothness across $c=0$.

## Uniqueness

For two sections agreeing on the chart, `section_ext` intersects their
open right stabilizers. Every $g$ has a right translate by this intersection
with nonzero lower left entry. When $c\ne0$ take the identity. Otherwise
$d\ne0$, and continuity of the lower unipotent map together with
`LocalField.exists_nonzero_mem_of_mem_nhds_zero` supplies a lower unipotent
in the intersection with parameter $t\ne0$. The translated lower left entry
is $dt\ne0$. The two sections agree there by `chart_factor` and covariance,
hence also at $g$. Applying this to the extension $T$ proves uniqueness.
