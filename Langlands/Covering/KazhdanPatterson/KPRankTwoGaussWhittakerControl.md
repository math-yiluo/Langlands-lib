# Local control from the rank-two Whittaker continuation

Corollary II.2.4 gives regularity for the finite Whittaker coefficient in the
closed dominant chamber away from the exceptional root character. It also
gives a limit at the exceptional base parameter after division by the finite
root factor and multiplication by the complex Jacquet values. The continuation
on p. 134 uses these clauses on the family of norm twists. [Kazhdan–Patterson,
*Metaplectic forms*, Corollary II.2.4 and p. 134.](https://www.numdam.org/item/PMIHES_1984__59__35_0/)

In rank two the only positive root is \((0,1)\). The real inducing gap is
\(\sigma+\operatorname{Re}(\nu_0-\nu_1)-1\), so the Eisenstein convergence
condition is \(2<\sigma+\operatorname{Re}(\nu_0-\nu_1)\). At \(\nu=0\), the
gap is positive for \(\sigma>1\). The exceptional character condition is
equivalent to the root character being the idele norm. The reverse implication
uses the defining root-power formula for lifts of this one root.

`hasKPRankTwoGaussLocalComparison_of_whittaker` assumes the convergence-chamber
comparison after multiplication by an entire function. The proof multiplies the
holomorphic representative by this function in the nonexceptional case. In the
exceptional case, the normalized limit and the nonzero Jacquet product give a
bound for the Whittaker coefficient multiplied by \(\nu_0-\nu_1\). Continuity
bounds the multiplier near zero and yields the corresponding bound for the
Gauss comparison. The inverse archimedean gamma product is entire because it is
a finite product of reciprocal complex gamma factors evaluated at affine
functions of the parameters.
