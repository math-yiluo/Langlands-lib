# Twisted stabilization on the global Hecke space: proof

`Langlands.Stabilization.Global.heckeTwisted` proves
[`HeckeTwistedStatement`](HeckeTwisted.md), the reduction of Arthur,
*The endoscopic classification of representations*, (3.2.3), pp. 134–137,
in the three twisted matrix models, with Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.8.1 (2),
p. 1241, as the comparison at individual pairs. The proof combines the
weight comparison, the pair sum, the spectral subtraction at a level and the
ordinary sum. The remaining steps are bookkeeping with finite supports,
which rests on stability of the ordinary residuals.

Fix the inputs of the statement: the weight laws `hW : HeckeCentre.Laws`,
the spectral laws `L : HeckeRegroup.Laws`, the fixed radius, pair sum,
component, proper, dictionary and ordinary sum statements, a twisted system
`P : D.Twisted B`, norms $N$, coefficients $d$, the invariant forms $I_t$ and
level parts $R_t$. Assume the hypotheses `D.Inputs`,
`P.system.Admissible`, the level expansions, semi-finiteness of $d$,
`B.Inputs N`, `PreservesSize B N`, the pair identities `AtPairs B d V` and
`P.Covers H N d I`. Write $\iota_j$ for `P.system.iota j` and $L_{j,t}$ for
`P.forms t j`, the residual `D.residual (P.site j) t`.

## The weights

For each representative $j$, the field `hW.weights` (a
`HeckeWeightStatement`) is applied to the global data `B.globalData j`. Its
other premises are the remaining fields of `hW`, the reductivity
`P.reductive` and the Cartan hypothesis `P.cartan j`. Its second conjunct is
specialized to the component order `P.modelOrder` and the model `P.model`.
Its last clause takes the two character modules `P.ambient j` and
`P.source j` and gives
`mwCoefficient (B.globalData j) = weight (B.datum j).datum P.modelOrder`.
Casting to $\mathbb C$ gives $\iota_j$ = `B.weight j`. This is the first
conclusion.

## Stability and vanishing

Fix $t\ge 0$. For every $j$ the site `P.site j` is quasisplit by `P.quasi j`,
so the field `stable` of `D.Inputs` shows that $L_{j,t}$ is stable: it takes
equal values on tests with equal stable orbital evaluations. Two
consequences are used throughout.

* *Independence of the match.* If $h$ and $h'$ both match the same test $f$
  at $j$, both have stable orbital evaluations `(P.M j).orbital f`, so
  $L_{j,t}(h)=L_{j,t}(h')$.
* *Vanishing off the active set.* If a test $h$ has zero stable orbital
  evaluations, stability compares it with $0$, so $L_{j,t}(h)=L_{j,t}(0)=0$.
  Let $a$ be a test of level $V\supseteq X.V$ and $j\notin B.E(V)$. The
  field `inactive` of `P.system.Admissible` gives
  `(P.M j).orbital (includeLevel a) = 0`. Every $g$ matching
  `includeLevel a` at $j$ therefore has zero stable orbital evaluations, and
  $L_{j,t}(g)=0$. This is the field `support` of `P.Identity t (I t)`.

*Extension by zero.* Given tests $h$ that match `includeLevel a` at the
active data $B.E(V)$, put $h'_j=h_j$ for $j\in B.E(V)$ and $h'_j=0$
otherwise. Each $h'_j$ with $j\notin B.E(V)$ matches `includeLevel a`,
because the stable orbital evaluations of $0$ are $0$, and so is the
orbital integral of `includeLevel a` by `inactive`. Thus $h'$ is a match at
every $j$.

## The sum on arbitrary matches

Fix $t\ge0$, a test $f$ and tests $h$ with $h_j$ matching $f$ for every $j$.
`P.Covers` gives a level $V\supseteq X.V$, a test $a$ of level $V$ with
`includeLevel a = f`, an adelic test $\varphi$ with
`H.AtTest I V a d S N φ`, spectral matches $g$ with `Matching B V φ g`,
Hecke tests $h'$ matching `includeLevel a` on $B.E(V)$, and ordinary
alignment `Aligned D (P.site j) (h' j) (sourceTest B j (g j))` for
$j\in B.E(V)$.

1. *The active terms.* For $j\in B.E(V)$, independence of the match gives
   $L_{j,t}(h_j)=L_{j,t}(h'_j)$. The first conjunct of
   `HeckeOrdinarySumStatement`, applied to the alignment, gives
   $L_{j,t}(h'_j)$ = `(sourceTest B j (g j)).atSize t`, and this is
   `value B j t (g j)` by definition: the piece at radius $t$ of the stable
   coefficients of the source `B.source j` on $g_j$.
2. *The trace on the level.* Case analysis on the only constructor of
   `HeckeLevi.AtTest` identifies the adelic twist, the spectrum and the norms
   with those of a joint datum `J : HeckeJoint X V`. It also supplies the
   pair comparison `pairs : H.PairTrace J S d a φ` and the fixed-radius
   inputs `H.AtRadius J t (I t)`. The last conjunct of
   `HeckePairSumStatement` (with the fixed radius statement and the fields
   `regroup`, `unit`, `finite` of `L`) gives
   $$I_t(\texttt{includeLevel }a)=\texttt{piece S J.norms d t φ}.$$
3. *Spectral subtraction.* The field `L.size` (a `HeckeSizeStatement`,
   whose premises are the other fields of `L`, with `regroup`, `unit` and
   `finite` each supplied twice, for both groups) is
   applied to $B$ with `B.Inputs`, `PreservesSize`, the places
   $V\supseteq$ `ram` from `pairs.good`, the unit condition `pairs.unit` and
   the matches $g$. Its clause for the semi-finite coefficients $d$, with
   `AtPairs B d V` (from `J.good` and `pairs.good`), gives
   $$\texttt{piece S J.norms d t φ}=\sum_{j\in B.E(V)}
   B.\mathrm{weight}(j)\cdot\texttt{value B j t (g j)}.$$
4. By steps 1–3 and the weights,
   $I_t(f)=\sum_{j\in B.E(V)}\iota_j L_{j,t}(h_j)$. The summands with
   $j\notin B.E(V)$ vanish by the vanishing above, so
   `hasSum_sum_of_ne_finset_zero` gives
   $$\textstyle\sum_j \iota_j L_{j,t}(h_j)=I_t(f)$$
   as a `HasSum` over all representatives. This is the field `sum`.

The field `existence` follows from `P.Covers`: the tests $h'$ it gives are
extended by zero to a match at every $j$.

## The finite identity at every level

Let $V\supseteq X.V$, $a$ a test of level $V$, and $h$ tests matching
`includeLevel a` on $B.E(V)$. Extend $h$ by zero to a full match $h'$. The
sum of the previous section gives `HasSum` with value
$I_t(\texttt{includeLevel }a)$. Since the summands with $j\notin B.E(V)$
vanish, the same function also has sum
$\sum_{j\in B.E(V)}\iota_j L_{j,t}(h'_j)$. Uniqueness of sums in
$\mathbb C$ (`HasSum.unique`) and $h'_j=h_j$ on $B.E(V)$ give
$$I_t(\texttt{includeLevel }a)=\sum_{j\in B.E(V)}\iota_j L_{j,t}(h_j),$$
which is `P.system.Total (I t) (P.forms t)`, the field `finite`. The level
here may differ from the covering level used for the sum.

## The centre and the conclusion

The field `central` is `H.central`. For the field `character`, every element
$z$ of `X.D.X` lies in the trivial subgroup, so $z=1$ and
`X.D.χ z = 1`; extensionality gives `X.D.χ = 1`.

Finally `P.system.Stabilizes I R P.forms` has four fields: admissibility and
the level expansions are hypotheses, the total identity is the finite
identity above, and the stable reductions of $L_{j,t}$ come from the field
`quasi` of `D.ProperAt (P.site j) t`, which `HeckeProperStatement` supplies
from `D.Inputs` and which applies by `P.quasi j`.

The dictionary and component statements enter only as premises of
`HeckeOrdinarySumStatement`, and the fixed radius statement only as a
premise of `HeckePairSumStatement`. Of the ordinary sum statement only the
identity at each radius for aligned data is used; its sums over the radii
and its second assertion are not.
