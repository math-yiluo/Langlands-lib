# Comparing the weighted expansions at a semisimple support: proof

`Langlands.Endoscopy.Weighted.Unramified.equisingularComparison` proves
[`EquisingularComparisonStatement`](EquisingularComparison.md) as the
conjunction of `centralSum`, `stableExpansion` and `regularComparison`.
The statement page gives the conventions and the source passages of
Mœglin–Waldspurger, II.4.5. The proof uses three results of
[`OrbitalGermProof`](OrbitalGermProof.md): `regularLift`, `transferGerm`
and `RowsNear.eventually_mem`.

Write $I_i$ for `A.eval i`, $J_j$ for `B.eval j` and
$\langle U\rangle_A$ for `regularSpan A U`, the span of the $I_i$ with
$i\in U$. For a representative $x$ of a central coset write
$x\cdot\delta$ for `D.atCenter x δ`, the translate of the lift of $\delta$.
In the comparison, $\mathrm{reg}$ is `m.regular`, $\rho$ is `root`, $w$
is `weight`, $r$ is `R.r`, $P$ is `H.ordinary.remainder`, $r^{\mathcal E}$
is `E.rE root weight` and $P^{\mathcal E}$ is
`H.endoscopicRemainder root weight`.

## Linear identities on regular spans

Every eventual identity in the proof is an identity between two linear maps
on distributions. It is checked on regular generators and then extended by
linearity.

* `eq_of_mem_regularSpan`: if $\varphi(I_i)=\psi(I_i)$ for all $i\in U$,
  then $\varphi=\psi$ on $\langle U\rangle_A$ (`LinearMap.eqOn_span`).
* `eventually_eq_of_mem_regularSpan`: suppose $\varphi(I_i)=\psi(I_i)$ on
  a set $U_0\in L$. Suppose also that for every $U\in L$ a family $d_j$
  eventually lies in $\langle U\rangle_A$ whenever $j\in V$. Taking
  $U=U_0$ gives $\varphi(d_j)=\psi(d_j)$ eventually for $j\in V$.

## The central sum

A coset `D.cell x` is the preimage of the compact open subgroup $K$ under
the continuous map $z\mapsto x^{-1}z$. It is therefore open and Borel
(`measurableSet_cell`). Left invariance (`measure_preimage_mul`) and the
normalization $\mu(K)=1$ give it measure one (`measure_cell`). If
$z\in xK$, then $z=x\,(x^{-1}z)$ with $x^{-1}z\in K$. Since $\chi$ is
trivial on $K$, $\chi(z)=\chi(x)$ (`χ_eq_of_mem_cell`).

In `centralSum`, put $a_x=\chi(x)^{-1}r(x\cdot\delta)$. The integrand
$z\mapsto\chi(z)^{-1}r(z\cdot\delta)$ equals
$\sum_{x\in P}a_x\mathbf 1_{xK}$ pointwise:

* if $z\in xK$ for some $x\in P$, disjointness removes all other terms.
  The first clause of `Resolves` and the constancy of $\chi$ give the
  value $a_x$;
* otherwise every indicator vanishes, and the second clause of `Resolves`
  makes the integrand zero.

Each term is the indicator of a constant on a set of finite measure, hence
integrable. Integrating term by term (`integral_finsetSum`) and using
`integral_indicator_const` with $\mu(xK)=1$ gives $\sum_{x\in P}a_x$.

## The stable expansion

`LiftGerms.eventually_average` treats one node. Assume
`LiftGerms.Expands L' V g'` and `IsGerm B L' g'`. Fix a representative
$x$ with diagonal germ $g_x$ and remainder $P_x$. The ordinary expansion
$r(\gamma)=r(g_x\gamma)+P_x(\gamma)$ holds for $\gamma=I_i$ on a set in
`nearClass x`. The translated lifts $x\cdot J_j$ eventually lie in every
regular span of `nearClass x`. By `eventually_eq_of_mem_regularSpan`, with
$\varphi=r$ and $\psi=r\circ g_x+P_x$, the expansion holds at
$x\cdot J_j$ for nearby $j\in V$. The intertwining clause replaces
$g_x(x\cdot J_j)$ by $x\cdot g'J_j$. These sets are intersected over the
finitely many representatives (`eventually_all_finset`).

On the resulting set, `centralSum` applies twice. It applies at $J_j$ by
the third clause of `LiftGerms.Expands`. It applies at $g'J_j$ by the
second clause, since $g'J_j$ lies in the local dual by the range condition
of `IsGerm`. Summing the expansions with the coefficients $\chi(x)^{-1}$ gives

$$
\mathrm{av}(J_j)=\mathrm{av}(g'J_j)+P_n(J_j),
$$

where $P_n$ is `LiftGerms.remainder`.

`LiftGerms.eventually_remainder_eq_zero` uses the vanishing hypotheses.
Each $P_x(I_i)=\sum_k r_k(G_k I_i)$, with $G_k$ the germ to the larger
Levi $k$ and $r_k$ its weighted form, vanishes eventually in `nearClass x`,
on the intersection over the finitely many larger Levis $k$. With
$\psi=0$, the same argument gives $P_x(x\cdot J_j)=0$ and hence
$P_n(J_j)=0$ for nearby $j\in V$.

`LocalComparison.eventually_s` and
`LocalComparison.eventually_stableRemainder_eq_zero` are proved by
well-founded recursion on `E.dim`, the measure that defines `Tower.s` and
`stableRemainder`. At a node $n$ both definitions are unfolded once:

$$
s_n=\mathrm{av}_n-\sum_i w_i\,s_{c_i},\qquad
P^{\rm st}_n=P_n-\sum_i w_i\,P^{\rm st}_{c_i}.
$$

The set from `eventually_average` is intersected with the sets for the
finitely many children (`eventually_all`), which the recursion supplies.
On this intersection, substituting the expansions of $\mathrm{av}_n$ and
of the $s_{c_i}$ turns $s_n(J_j)=s_n(g'J_j)+P^{\rm st}_n(J_j)$ into a
ring identity. The vanishing of $P^{\rm st}_n(J_j)$ follows in the same
way. `stableExpansion` returns
the expansion and, under `LocalComparison.Vanishes`, the expansion with
zero remainder.

## The comparison on a regular lift

In `regularComparison`, let $g$ be `H.ordinary.diagonal` and $g'$ be
`H.stable`, and fix $\tau$ in the local stable dual and $U\in L'$.
Three neighborhoods in $L'$ are used.

* $U_1$, from `transferGerm`: $g(T^*\delta)=T^*(g'\delta)$ for
  $\delta\in\langle U_1\cap\mathrm{reg}\rangle_B$.
* $U_2$, from `LocalComparison.eventually_s` at every root: for regular
  $j\in U_2$, $s_{\rho(i)}(J_j)=s_{\rho(i)}(g'J_j)+P^{\rm st}_{\rho(i)}(J_j)$
  for all $i$. There are finitely many roots.
* $U_3$, from `RowsNear.eventually_mem`: the subspace
  $\{\gamma: r(\gamma)=r(g\gamma)+P(\gamma)\}$ contains $I_i$ eventually
  along $L$ by `LeviGerms.Expands`, so it contains $T^*J_j$ for nearby
  regular $j$.

`regularLift`, applied to $g'$ and the detecting locus `m.regular`, gives
$\delta\in\langle U\cap U_1\cap U_2\cap U_3\cap\mathrm{reg}\rangle_B$ with
$g'\delta=\tau$. Hence $\delta\in\langle U\cap\mathrm{reg}\rangle_B$ and
$g(T^*\delta)=T^*g'\delta=T^*\tau$. Three linear identities hold at
$\delta$ by `eq_of_mem_regularSpan`:

1. $r^{\mathcal E}(\delta)=r(T^*\delta)$, from the hypothesis on every
   matching generator;
2. $r^{\mathcal E}(\delta)=r^{\mathcal E}(\tau)+P^{\mathcal E}(\delta)$,
   from the root expansions on $U_2$ summed with the weights, and
   $g'\delta=\tau$;
3. $r(T^*\delta)=r(T^*\tau)+P(T^*\delta)$, from $U_3$ and
   $g(T^*\delta)=T^*\tau$.

Adding (1) and (3) and subtracting (2) gives
$r^{\mathcal E}(\tau)-r(T^*\tau)=P(T^*\delta)-P^{\mathcal E}(\delta)$,
where $r(T^*\tau)$ is `R.transferred T τ`.

For the vanishing corollary, assume `H.Vanishes L`. All larger Levi germs
on the ordinary side vanish eventually along $L$, so $P(I_i)=0$
eventually. `RowsNear.eventually_mem` with the kernel of $P$ gives
$P(T^*J_j)=0$ for nearby regular $j$.
`LocalComparison.eventually_stableRemainder_eq_zero` at each root gives
$P^{\mathcal E}(J_j)=0$ nearby. The first part, applied with $U$ the
intersection of these two sets, gives a $\delta$ with
$P(T^*\delta)=0$ and $P^{\mathcal E}(\delta)=0$ by linearity. Hence
$r^{\mathcal E}(\tau)=r(T^*\tau)$.

The finite dimension of the local quotients enters only through
`regularLift` and `transferGerm`.
