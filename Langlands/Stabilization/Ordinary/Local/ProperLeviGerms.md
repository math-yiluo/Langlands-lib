# Comparing the weighted germs in proper Levi subgroups

`Langlands.Stabilization.Ordinary.Local.ProperLeviGermsStatement` combines
three deductions in orbital quotients. They explain the triangular comparison
in Arthur, *A stable trace formula III. Proof of the main theorems*, §§1, 3,
printed pp. 12–13, 30–31 and 35–36, (1.2)–(1.3) and (3.3)–(3.6)
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
The form of the distribution-valued expansions is motivated by
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.2.3, II.2.5(i), II.2.6, printed pp. 263, 264, 267
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## Uniformity

The germ filter $F$ on $X$ can incorporate the restriction to strongly
$G$-regular arguments. With $A$ a `SimultaneousTransfer.Tests` orbital
quotient, take a finite-dimensional subspace $U\subseteq(A.Q)^*$ and a
subspace $N\subseteq A.Q$. In `Germs.UniformGermAnnihilation`, if $d_i\in U$
vanishes eventually on each individual $f\in N$, then $d_i\in N^\perp$
eventually. The neighbourhood in the conclusion works for all $f$ at once.
Only the image of $N$ in $U^*$ needs to have a finite basis for this argument.

## Ordinary comparison

In `Germs.ProperLeviGermComparison` the indices $a$ are the proper Levi
subgroups containing the inducing Levi. Each `below a` lists the lower terms
in its expansion. The natural number `rank` must decrease strictly along
this relation. For each $a$, the two germ representatives $g_a,g^E_a$ take
values in a common finite space $U_a$ of orbital distributions, in applications
over the image of the stable class. The regular identity of the local
induction hypothesis in $a$ and the two expansions give, for each test $f$
in the quotient of $a$ and all sufficiently near $i$,

$$
g^E_a(i)(f)+\sum_{b\in\mathrm{below}(a)} w^E_{ab}(g^E_b(i),f)
= g_a(i)(f)+\sum_{b\in\mathrm{below}(a)} w_{ab}(g_b(i),f).
$$

Here the ambient term is ordinary evaluation in both expansions. The other
input is equality of the two lower evaluations $w^E_{ab}(\delta,f)$ and
$w_{ab}(\delta,f)$ for every singular argument $\delta\in U_b$ by local
induction in $a$. These hypotheses imply $g^E_a=g_a$ as germs for every
$a$, hence equality of their coordinates in any one basis. No comparison
of the germs is assumed at the bottom of the order.

## Stable support

`Germs.ProperLeviStableGermSupport` takes the extended basis $b_j$ in $U$
and a set of allowed labels whose span contains $U\cap N^\perp$. For
$f\in N$ the regular identity and expansion must give

$$
h(i)(f)+\sum_r k_r(i)s_r(f)=0
$$

near the class, with each $s_r(f)=0$. The index $r$ may group a lower Levi,
a datum and a stable basis index, with its scalar weight included in $k_r$.
Then $h(i)$ annihilates $N$ and its coefficients outside the allowed set
are zero on a common neighbourhood. For a nonprincipal datum use all tests
and no allowed labels. For a principal datum use the stably null tests and
the stable subset of the extended basis. The span condition in this latter
case is the forward implication of the stable basis property, as in
`Geometric.DistributionBasis.StableSpan` for a family of places.

These comparisons isolate consequences of the induction hypotheses on proper
groups. They do not construct the weighted expansions or identify the
weighted evaluations with their endoscopic analogues. The one-group orbital
integrals and the p-adic weighted expansions belong respectively to the Trace
Formula programme and the local weighted stabilization of MW II–III. No
regular theorem at the ambient group is used.
