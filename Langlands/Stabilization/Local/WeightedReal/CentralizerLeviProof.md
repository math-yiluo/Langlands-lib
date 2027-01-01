# Restriction of the inverse centralizer coefficients to a Levi

`LogGerms.centralizerLevi` proves `CentralizerLeviStatement`. It compares the
coefficients used in the recursive calculation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.6.2,
p. 566, remark (1), and p. 567, (4)–(5). The comparison holds pointwise for
functions in the logarithmic algebra of V.6.1, pp. 564–565. It concerns the
coefficients and their signed lifts. The orbital integral expansion in the
proof of V.6.2 is a separate step.

## The Levi interval and the two tables

Fix a Levi split space $K$ in the initial space $a$. Write $U$ and $V$ for
the subsets of the ambient roots $R$ and centralizer roots $T$, respectively,
that vanish on $K$. The proof uses the geometric conclusions of `germLevi`.
The roots $U$ form a root set with central space $K$, and the Levi spaces
for $(U,a)$ are precisely those for $(R,a)$ that contain $K$. The auxiliary
coefficients and scales in `germLevi` may therefore be taken to be zero
and one, respectively.

By `restrictedRoot_nested`, projection to $L\le a$ preserves an equality
$\delta|_a=m\,\gamma|_a$. If $\delta|_L$ is nonzero, both $\delta|_a$ and
$\gamma|_L$ are nonzero. Thus `smaller_rays` transports the positive rational
ray condition to $L$. For $K\le L$ and $\delta\in V$, projecting again to
$K$ gives $0=m\,\gamma|_K$. Since $m>0$, the ambient representative
$\gamma$ belongs to $U$. This proves `subsystem_rays`.

The line condition on $\rho(\delta)$ passes from $T$ to $V$ by inclusion.
For each system, `table_exists` uses `centralizerGerm` row by row to show
that the chamber values belong to the logarithmic algebra and equal one
on the diagonal. It uses those functions on comparable pairs $J\le L$ in
the Levi interval and sets the remaining entries to zero.

## Why the entire coefficient sum survives

Let $K\le J\le L\le a$ and take a chamber $P$ at $L$ for the ambient
roots vanishing on $J$. Each root $\delta$ selected by `centralizerPositive`
satisfies $\delta|_L=m\,\gamma|_L$ for some $\gamma\in P$ and positive
rational $m$. Projection to $J$ gives zero and so does projection to $K$
(`selected_vanish`). Thus the same roots are selected in $V$ and $T$.

For each selected restriction $\alpha=\delta|_L$, every $\beta\in T$ with
$\beta|_L=\alpha$ satisfies $\beta|_K=\delta|_K=0$. Consequently
\[
  \{\beta\in V : \beta|_L=\alpha\}
  = \{\beta\in T : \beta|_L=\alpha\}.
\]
This identifies the sums of projected vectors `projectedRho` in II.1.9,
p. 209, (3). In `restriction_product` the products on p. 210 thus have
the same factors for every common base $b:L\to\mathbb R$ and every
spectral parameter.

Imposing vanishing on $J$ after vanishing on $K$ retains exactly the roots
vanishing on $J$. At a common height, `same_value` now identifies the two
`cM` sums term by term for the exponential base. Their `familyZeroValue`
expressions use the same function and the same regular approach to zero,
so the corresponding table entries agree.

## Central translation and the inverse row

Let $H$ be regular for $(R,a)$ and take $Y\in a$ with $Y-H\in K$.
In `compatible_rows`, `germRestriction` first shows that $H$ is regular
for $(U,a)$. Since $K$ is its central space, $Y$ is regular there as well,
and every logarithmic function for $(U,a)$ has the same value at $Y$ and
$H$. Thus for **any** two centralizer tables the smaller entry at $Y$
equals the ambient entry at $H$ on every comparable pair in the interval.

The lemma `row_restrict` applies evaluation to the recursion (4) and
argues by induction on $\dim E-\dim J$. Both inverse rows have value one
at $J=a$. Otherwise each contributing summand uses $J<L$, so $K\le J$
implies $K\le L$. Restricting the sum to the smaller interval therefore
discards only zero terms. The induction hypothesis identifies the inverse
coefficient at $L$, and the table comparison identifies the other factor.
At $J=K$, multiplying the common value by $(-1)^{\dim a-\dim K}$ and
letting it act on the same vector in any complex vector space gives the
equality of evaluated `inverseLift` terms in (5).
