# Proof of descent for the root-cover expression

`rootFactor` proves `RootFactorStatement` using `DescentStatement` twice,
for the endoscopic cover and for the auxiliary extension.

Let $p$ be the genuine pinning function on the root cover $R$. The function
$e\mapsto\epsilon p(e)^{-1}$ is anti-genuine, including where it vanishes.
The descent law transports it to an anti-genuine function on the other
extension by multiplication by the relative character. Evaluating at the
lift used in `primeOnTorus` identifies the transported function with the
defined expression. The same law at every lift proves independence. Since
the character is unit-valued, vanishing with nonzero $\epsilon$ is equivalent
to vanishing of $p$ at every point in that fibre. For the variation formula,
use the same selected lift twice and expand the inverse of a product.

In the comparison, specialize the character identity first to a root kernel
element and the identity in the other extensions, then to an auxiliary kernel
element and the other identities. These specializations give the restrictions
of $\chi\delta$ needed for descent with the prescribed KS character. For any
compatible pair $(x,y)$ of lifts to the endoscopic and auxiliary extensions,
pick one root lift $e$ above their common projection. Substitute the two
lift formulas. The character identity on $(e,x,y)$ changes $\chi(e)\delta(y)$
to $I(e,x)\mu(x,y)$, with the same scalar and pinning terms on both sides.
