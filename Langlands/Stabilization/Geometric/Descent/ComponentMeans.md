# Component averages on descendant tests

The finite component actions in Arthur, *A stable trace formula II.
Global descent formulas*, §1, pp. 11–12, 14, give two ways to average
unipotent distributions. One may average distinct labels or pull a test
back once for every component. This module proves their compatibility
on the full unipotent families, including the distributions of pp. 16–17.

Let $C$ act on the labels by $\rho$, let $s=C a$, and suppose that
$E_a(u_c)=E_{\rho(c)a}(t)$. The evaluation of $E_a$ on `componentMean u`
is $|s|^{-1}\sum_{b\in s} E_b(t)$. Indeed, in
$$
  \sum_{b\in s}\sum_{c\in C} E_{\rho(c)b}(t),
$$
each inner sum agrees with the one at $a$ by right translation in $C$.
After interchanging sums, each component permutes $s$. Both cardinalities
are nonzero, so division gives the claim.

`LocalDescendant.RationalMean` uses lifts of the quotient of rational
centralizer points by the rational points of its neutral component.
`LocalDescendant.StableMean` uses rational points of the component scheme,
realized by automorphisms of the chosen descendant. In this case one first
represents the test on the specified component modulo stably null tests.

Surjectivity of the relevant projection and the test closure conditions
give existence. The action on the distributions identifies evaluations
on the pulled-back tests with those at translated labels. Stable forms
also annihilate the change of representative. Consequently `RationalMean.eval`
and `StableCompatible.stableMean_eval` hold for every choice in the
construction. The resulting test vectors themselves need not be unique.
