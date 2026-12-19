# The two regular sums in orbital coordinates: proof

`Langlands.Endoscopy.Weighted.Unramified.regularSums` proves
`RegularSumsStatement` from [RegularComparison](RegularComparison.md). It
uses two results proved in other modules: the central sum formula
`centralSum` (`CentralSumStatement`) of
[EquisingularComparisonProof](EquisingularComparisonProof.md), and the
evaluation `regularRow` (`RegularRowStatement`) of the transpose of Levi
transfer on the transferred regular row, from
[RegularNormalizationProof](RegularNormalizationProof.md). The rest of the
proof unfolds the definitions.

## Stable identification

`Tower.s_apply` evaluates the defining recursion of `Tower.s` at a
distribution $\delta$:
$$
E.s(n)(\delta)=\operatorname{average}_n(\delta)-\sum_{i\in \mathrm{Proper}(n)}
 w(n,i)\,E.s(\operatorname{child}(n,i))(\delta).
$$

`stableIdentification` proves `StableIdentificationStatement`. Fix an
index $j$ and a `StableIdentification` $V$ with scalar tower $H$, node map
$n\mapsto y_n$ and raw values $J$. We show
$E.s(n)(\operatorname{ev}_j)=H.\mathrm{stable}(J,y_n)$ by strong induction
on $d=E.\dim(n)$, for all nodes of dimension $d$ at once. Expand the left
side by `Tower.s_apply` and the right side by `StableTower.stable_eq`.

* The cosets indexed by $P_n$ are disjoint and resolve $\operatorname{ev}_j$
  (fields `disjoint` and `resolves`). So `centralSum` rewrites
  $\operatorname{average}_n(\operatorname{ev}_j)$ as the finite sum
  $\sum_{x\in P_n}\chi_n(x)^{-1} r_n(\operatorname{atCenter}_n(x)(\operatorname{ev}_j))$,
  and the field `ordinary` identifies this sum with $J(y_n)$.
* The two subtraction sums are reindexed along the bijection
  $\mathrm{Proper}(n)\simeq H.\mathrm{proper}(y_n)$ of the field `children`
  (`Fintype.sum_equiv`). Let $i$ be a proper child and $i'$ its image
  under the bijection. The field `child` rewrites $H.\mathrm{child}(y_n,i')$
  as $y_{\operatorname{child}(n,i)}$. Since
  $E.\dim(\operatorname{child}(n,i))<d$, the induction hypothesis identifies
  the two stable values. The field `weight` gives
  $w(n,i)=(H.\mathrm{index}(y_n,i'):\mathbb Q)^{-1}$, whose image in
  $\mathbb C$ is $(H.\mathrm{index}(y_n,i'):\mathbb C)^{-1}$.

## Regular evaluations

Let $P$ be a `RegularData` over $F$ and $j$ a regular index.

* `RegularData.endoscopic_eval`: by the definition of `Tower.rE`,
  $P.\mathrm{endoscopic}(\operatorname{ev}_j)$ equals
  $\sum_q c(q)\,E.s(\operatorname{root}(q))(\operatorname{ev}_j)$. Here $c$ is
  `EndoscopicLifts.coefficient` and $q$ runs over the induced elliptic lifts.
  Stable identification for $V=P.\mathrm{scalar}(j)$ turns each term
  into $H.\mathrm{stable}(J,y_{\operatorname{root}(q)})$. By the field
  `stable` this is the stable summand of $P.\mathrm{sums}(j)$ at $q$. The
  result is `endoscopicRegularSum`, the endoscopic scalar sum.
* `RegularData.transferred_eval` (for $F$ of characteristic zero) applies
  `regularRow` to the data of $P$: the moving matrix $\theta$, the matching
  and its transfer, and the subgroups $M$ and `split`. It also uses the
  representatives, connected subgroups, orbital indices, factors and
  integrals of $P.\mathrm{sums}(j)$. The hypotheses are the fields `levi`,
  `abelian`, `contains`, `row` and `integral`. By definition, the
  conclusion is the transferred scalar sum `transferredRegularSum`. The
  representatives `Rep j` live in the universe of the orbital indices, so
  `regularRow` is used with its representative universe equal to that one.

`regularBridge` proves `RegularBridgeStatement`. Its first conjunct
consists of the two evaluations. For the second, `RegularData.OnRegular`
gives the identity of the two scalar sums at every datum and every regular
index. The two evaluations carry it to the forms.

Finally `regularSums` is the conjunction of `stableIdentification` and
`regularBridge`.

The page of the statement, [RegularComparison](RegularComparison.md),
describes its mathematical content and sources.
