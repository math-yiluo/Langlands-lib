# A pure tensor from regular orbital germs

The identity (ECR2) in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§1.6 p. 22, tests against a matching **pair** of factor functions. A general
transfer to a product space may only be given as a sum of tensors. Linearity
alone gives no matching preimage for the individual terms.
`Langlands.Endoscopy.Outer.PureTransferStatement` is a sufficient criterion
for producing one matching tensor with prescribed nilpotent integrals on
the Lie algebras. It is an internal implication on Schwartz–Bruhat spaces.

## The three orbital families

Let $R$ index the regular comparisons. The three families $A,B,C$ have
possibly different test spaces $X,Y,Z$, each with a topology. Write $I_t$
for one family's `orbital t`, a complex linear functional on locally constant
compactly supported functions. Its `nil` consists of $M$ (`regular`) and a
finite list $M_j$ (`other`). An isolating test has $M(f)=1$ and $M_j(f)=0$
for every $j$. The list includes other regular orbits when present.

`Laws` requires the following properties for each family.

* There is a test killing every $M_j$ with $M(f)\ne 0$. The three choices
  are independent. In the orbital interpretation, a compact open neighborhood
  of a point of the chosen regular orbit meeting no other nilpotent orbit,
  with nonzero orbit mass, suffices.
* For each test $f$, for all sufficiently large $k$ and all $t$ in `small k`,
  $$I_t(f)=a(t)M(f)+\sum_j a_j(t)M_j(f).$$
  The leading germ $a$ is constant along each specified `ray t n`, and this
  ray eventually enters every `small k`.
* `truncate k` preserves all nilpotent integrals and multiplies the whole
  orbital function by the indicator of `small k`.

The two target families have `StableLimit`. For every test the orbital
values along each ray converge to a limit independent of the ray. The limit
is allowed to depend on the test. `Transfers` requires that for each $f$,
$I^A_t(f)$ is a finite sum of products $I^B_t(g_j)I^C_t(h_j)$ for **all** $t$.
The small set on $A$ is the intersection of those on $B,C$ at each depth.
At a single parameter `split` all three leading germs have value one.

## Conclusion and argument

There exist isolating tests $f,g,h$ with
$I^A_t(f)=I^B_t(g)I^C_t(h)$ on all of $R$. Indeed, finite sums and products
preserve the independence of the ray limit, giving it on $A$. On each side,
rescale the separating test by its nonzero regular integral's inverse. Along
any ray its orbital values are eventually the leading germ at the initial
parameter. Comparing limits with the split ray makes this germ identically
one. Choose a common sufficiently large depth for the three expansions.
Truncate the three tests there. All three orbital functions become indicators,
and the intersection law gives the desired product.

## Intended specialization and sources

In descent at the pinned involution of an even orthogonal group, the intended
$X$ is the Lie algebra of the odd special orthogonal connected centralizer.
The intended $Y,Z$ are symplectic Lie algebras. Take regular pairs whose
combined eigenvalues are regular on $X$. On $A$ take the transfer-weighted
sum of normalized rational orbital integrals, and on each factor the stable
normalized integral. Squared uniformizer powers give the rays. An upper bound
on the absolute values of **all** eigenvalues gives the intersection law,
since the extra zero in odd dimension satisfies every positive bound. The
truncations are multiplication by the corresponding invariant indicators.
These interpretations, the expansions, stable limits, the split calibration
and unrestricted transfer are inputs to this criterion. It asserts no group
transfer or character expansion.

* AGIKMS, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  §1.6 pp. 22–23, especially Remark 1.6.1.
* S. Varma, *On descent and the generic packet conjecture*, Forum Math.
  29 (2017), `varma-descent-generic-packet-2017-pdf`, SHA-256
  `e906413801aee07fff242bd82c757bdd4cfa6741a8190dffd219db63d289199a`,
  Notation 2.1 and 2.5 pp. 114–116 (normalized integrals and neighborhoods),
  §§3.3.3–4 p. 124 (standard and nonstandard transfer), §6.4.1 pp. 150–151
  (measures, Shalika limits on the minimal Levi and Remark 6.23) and Lemma
  6.24 p. 152 (comparison at regular points in those tori). The criterion
  above adds hypotheses on **every** ray and derives the tensor assertion.
