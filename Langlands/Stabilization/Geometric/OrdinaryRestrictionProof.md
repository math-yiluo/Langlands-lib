# The MW class distribution and the ordinary orbital residual

`Langlands.Stabilization.ordinaryRestriction` proves
[`OrdinaryRestrictionStatement`](OrdinaryRestriction.md). The comparison
uses the recursion of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VI.5.2, p. 694, and the ordinary orbital
expansion of Arthur, *A stable trace formula I. General expansions*,
§7, (7.1)–(7.2) and (7.6), pp. 92–93 and 95–96. The restriction data
supply the localization of the invariant and lower distributions and
the matching of tests.

## The proper contribution at one fibre index

Fix a part $p$ and an index $x$ in its ordinary fibre. It consists of a
representative $e$, an auxiliary stable index $d$ and its recorded image
$\delta$ in $p$. Write $c_x$ for `lowerFibre orbital p x`, $w_x$ for the
weight of $e$ and $B_\delta$ for the endoscopic basis functional. For an
MW datum $j$ let $g_j$ be the extension of the lifted transfer of $f$,
$\iota_j$ the MW coefficient and $E_j(x)$ the value of `auxiliaryAt` for
$\sigma j$ and $g_j$ at the pair $(e,d)$. The lemma `row` proves
$$
  \sum_j \iota_j\, (c_x E_j(x)) = c_x\, (w_x B_\delta(t)).
$$

If $e=\sigma j$, injectivity of $\sigma$ and extension by zero leave
only the summand at $j$. The lemma `old` applies `MatchesBasis` to the
matching tests $t,g_j$ and uses the recorded image to give
$E_j(x)=B_\delta(t)$. The weight identity gives $\iota_j=w_x$.
If $e$ lies outside the image of $\sigma$, every $E_j(x)$ is zero and
`ramified` gives $B_\delta(t)=0$.

## Summation and stable comparison

`System.OrdinaryRestriction.identify` applies `System.stableWith_satisfies`
with the chosen lifts. Evaluating at the class $O$ and test $f$ gives the
invariant term minus the weighted transfers. The `invariant` hypothesis
expands the first term over $P$. In each transfer, `lower` expands the
child distribution summed over the corresponding classes on its lifted
test. Two finite sum interchanges move the sum over $j$ inside the sum
over $p\in P$ and then inside the support of `lowerFibre` at $p$.
Applying `row` gives exactly `CoefficientFibre.proper` evaluated on $t$,
counting distinct preimages of the same $\delta$ separately. Subtraction
therefore gives
$$
  S.SA(i,O)(f)=\sum_{p\in P} R_p(t),\qquad
  R_p=\mathrm{invariantBlocks}_{\rm orbital}(p)
       -\mathrm{properSum}_{\rm orbital}(p).
$$

For two restrictions with the same ordinary case and set $P$, apply
`identify` to each. When the ordinary group is quasi-split,
`OrbitalLevis.PartComparison` on $p\in P$ puts `stablyNull` in the
kernel of $R_p$. Thus $R_p(t-t')=0$ for the given difference, and
linearity gives $R_p(t)=R_p(t')$. Summing over $P$ proves equality of
the two MW evaluations, even when the two restrictions use different
auxiliary identifications.
