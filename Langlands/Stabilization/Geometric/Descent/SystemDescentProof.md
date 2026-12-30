# Determination of the individual rational terms in invariant descent

`systemDescent` proves [SystemDescentStatement](SystemDescent.md). It gives
Arthur's invariant formula (*A stable trace formula II. Global descent*, §1,
pp. 12–13, (1.4)–(1.5)) under the stated hypotheses. The uniqueness of the
inner scalars follows from the freedom to choose the measured slices
independently at different rational classes.

Fix the central extension $q$ with quotient $Q$. The induced class number
and rational component ratio hypotheses give
`RationalFibre.eventually_boundedRep`. Thus for all sufficiently large $S$,
uniformly in the subsequent choices allowed in the statement, each rational
class of nonzero weight has a bounded lift. For an admissible elliptic label
$e$, write $D$ for the rational fibre of its semisimple part and $w(d)$ for
the quotient indicator at the image levels using the canonical representatives.

## Descent for any realization

Take any $a : D \to \mathbb C$ satisfying `terms`. At every $d$ with
$w(d)\ne 0$, choose witnesses for $a(d)$ consisting of a bounded representative
and a `SystemSlice` admitting the required measured data. These choices give
an invariant sum $Z$ by `SystemSlice.sum`. By `InvariantSum.inner_eq`, its
inner scalar is $a(d)$ at every such $d$. At weight zero both functions
vanish by definition. Hence $Z.\mathrm{inner}=a$.

`SystemSlice.completeRows` uses the measured data and the component and
unipotent hypotheses to give complete rows for the same terms with the
common raw function $f$. Membership of each descendant case in the fixed
solution supplies its elliptic support conditions, from the simultaneous
recursion of Arthur I, *General expansions*, §7, (7.1)–(7.4). On the ambient
side the explicit projection at $e$ suffices, so the proof needs no separate
use of ambient membership. The raw comparison and projection inputs of
Arthur I, §2, (2.4), (2.6) remain hypotheses.

Apply `InvariantSum.CompleteRows.descent` with the projection and
[the regrouping theorem `invariantDescent`](InvariantDescentProof.md).
It gives finite support of the weighted terms and identifies their sum
with $C.a_{\rm ell}(e)$. For any other representatives $b$ of the same
classes, `InvariantSum.weight_eq_image` identifies the weight pointwise
with the indicator $w_b$ at $b$. Substituting the equality of the inner
functions now gives
$$
  \operatorname{supp}(d\mapsto w_b(d)a(d))\text{ finite},\qquad
  C.a_{\rm ell}(e)=\sum_{d\in D} w_b(d)a(d).
$$
This argument requires no finiteness assumption on $D$.

## Existence and uniqueness

Choose a bounded representative at each nonzero weight using the uniform
result above. The pointwise slice hypothesis supplies a measured slice at
each chosen lift. The inner function $a_0$ of the resulting sum satisfies
`terms`, including the extension by zero.

For any other realization $a$ and any $d$ of nonzero weight, replace only
$a_0(d)$ by $a(d)$ to get $g$. The conditions in `terms` are pointwise,
so they hold for $g$. Apply descent to $g$ and $a_0$ with the canonical
representatives. Their weighted sums both equal $C.a_{\rm ell}(e)$.
The lemma `eq_at_of_weighted_sums_eq` subtracts the sums using finite
support and reduces the difference to its only possible nonzero term,
$$
  0 = w(d)g(d)-w(d)a_0(d).
$$
Cancelling $w(d)$ gives $a(d)=a_0(d)$. At weight zero the extension rule
gives this equality directly. Thus the scalar function is unique, even
though its realizing lifts and slices may vary.
