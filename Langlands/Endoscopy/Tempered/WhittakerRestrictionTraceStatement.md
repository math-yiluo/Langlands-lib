# The normalized trace on an open subgroup

`WhittakerRestrictionTraceStatement` isolates the source side of Remark D.2.2 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, p. 182. The occurrence calculation is a derived version of the generic coefficient argument of Appendix D.4, pp. 188–189. It allows repetitions after restriction.

Let $H$ be open of finite index $m$ in a totally disconnected locally compact Hausdorff group $G$. Use Haar measure on $H$ obtained by restricting that of $G$. For a finite family $R_b$ of admissible representations, take equivariant operators $T_b$ including their pairing factors. Assume the restrictions to $H$ are admissible with specified finite splittings into irreducibles. For $N\le H$ use the character $\xi$ of $N$, transported to its copy in $H$. Assume

* precomposition by $T_b$ fixes every $(N,\xi)$-functional on $R_b$,
* the sum of the full Whittaker dimensions is $m$, and
* each irreducible occurrence on $H$ has Whittaker space zero or of dimension one.

Here the dimension sum uses `Module.finrank`. The splittings and last condition ensure finiteness. The group index is required to be nonzero in Lean's natural number convention.

`WhittakerRestriction.onSubgroup` keeps the same linear operator. `WhittakerRestriction.ConnectedTrace` asserts that the restricted family fixes every generic summand pointwise and has exactly $m$ generic occurrences. For every test $f$ on $H$, the full operator sum on its zero extension equals the restricted operator sum. Dividing by $m$ gives

$$
\frac1m\sum_b\operatorname{tr}(R_b(\widetilde f)T_b)
   = \sum_a \frac{c_a}{m}\Theta_a(f),
$$

where $a$ runs over all occurrences, $\Theta_a$ is the corresponding $H$-character, and $c_a$ is the scalar of the diagonal block. Each generic $c_a$ equals one before division. The generic terms have total normalized coefficient one, realized by a single test giving the generic indicator on the listed characters. No separation of equivalent copies is needed.

For even orthogonal groups the intended $H$ is the identity component on rational points. The full operators, their Whittaker invariance, the rank sum and the splittings are inputs here. This statement does not identify a stable distribution or assert an intertwining relation.
