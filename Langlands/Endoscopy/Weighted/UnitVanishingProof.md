# Proof of the vanishing of the unit integral off the conjugates of the unit

`Langlands.Endoscopy.Weighted.unitIntegralVanishingStatement_holds` proves
[`UnitIntegralVanishingStatement`](UnitVanishing.md) at all universe levels.

**Support.** The integrand `twistedIntegrand` is the descent to
$H'\backslash G$ of $x\mapsto\mathbf 1_{\tilde K}(x^{-1}\delta x)\,
\omega(x)\,v(x)$. A point of the quotient is the class of some $g\in G$
(`Quotient.inductionOn`), where the integrand takes the value of this
function at $g$ by definition. Since $g^{-1}\delta g\notin\tilde K$, the
indicator `TwistedUnit.test` vanishes there (`Set.indicator_of_notMem`), so
the integrand is the zero function. The Bochner integral of zero is zero
(`integral_zero`) and the discriminant factor multiplies zero.

**Compactness in a Hausdorff topological group.** Three auxiliary lemmas.

* `isCompactElement_conj`: if the closure $C$ of $\langle z\rangle$ is
  compact, the image of $C$ under $x\mapsto hxh^{-1}$ is compact, hence
  closed, and contains $\langle hzh^{-1}\rangle$ (`conj_zpow`); so the
  closure of $\langle hzh^{-1}\rangle$ is a closed subset of a compact set.
  `isCompactElement_conj_iff` adds the converse by conjugating back.
* `isCompactElement_mul_of_mem_normalizer`: let $A$ be a compact subgroup
  and $c$ a compact element normalizing $A$. Then $\langle c\rangle$ lies
  in the normalizer of $A$, so $A\sqcup\langle c\rangle$ has underlying set
  $A\langle c\rangle$ (`Subgroup.coe_mul_of_right_le_normalizer_left`).
  For $a\in A$ the group $\langle ac\rangle$ lies in
  $A\sqcup\langle c\rangle$, hence in $A\cdot\overline{\langle c\rangle}$,
  which is compact (`IsCompact.mul`) and closed; the closure of
  $\langle ac\rangle$ is therefore compact.

**The realization.** For a `TwistedRealization`, $j(g^{-1}xg)=
i(g)^{-1}j(x)i(g)$, so compactness of points is conjugation invariant
(`realization_isCompactElement_conj_iff`). The relation $Kb=bK$ gives,
for each $k\in K$, some $k'\in K$ with $b\,k=k'\,b$ and conversely; applying
$j$ shows that $j(b)$ normalizes $i(K)$
(`realization_origin_mem_normalizer`). The image $i(K)$ is compact, as
$K$ is compact and $i$ continuous, and $j(kb)=i(k)j(b)$; the second
auxiliary lemma gives that every point of $\tilde K$ is compact when $b$ is
(`realization_unit_isCompactElement`). These are assertion 2.

**The transferred sum.** If `γCompact` fails, fix $q$. The point
$\delta_q$ lies in the locus (`MatchingRepresentatives.mem`), so it is not
compact. If some conjugate $g^{-1}\delta_q g$ were a point $kb$ of
$\tilde K$, it would be compact, and by conjugation invariance so would
$\delta_q$. Hence the support assertion applies at $\delta_q$ with its own
data, the integral vanishes, and the $q$-th term
$\Delta_q\cdot 0/[\,\cdot\,]$ is zero; the sum is zero by
`Finset.sum_eq_zero`. If `diagram` fails, any $q$ would give the point
$\delta_q$ of the locus and hence a diagram, so every term is excluded by
contradiction and the sum is again zero.

The proof uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.
