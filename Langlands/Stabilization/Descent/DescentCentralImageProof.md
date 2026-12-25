# Comparing two central cocycles

`Langlands.Stabilization.Descent.descentCentralImage` proves
`DescentCentralImageStatement` by the centrality argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.5(5), pp. 878–879.

First pass to representatives in algebraic first cohomology; the private
lemma `central_ratio` does this for `mapH1`. In the Library's convention
(`Endoscopy.TwistedConjugacy.H1`) the change of cochain from $j(a)$ to
$j(b)$ by $g$ means that for every $\sigma$,

$$
j(b_\sigma)=g^{-1}j(a_\sigma)\sigma(g).
$$

The product $yx^{-1}$ in $H^1(\Gamma,Z)$ is represented by the pointwise
cocycle $b_\sigma a_\sigma^{-1}$ (`mulCocycle` and `invCocycle` of
`Endoscopy.LocalDuality.AbelianH1`). Moving the central element
$j(a_\sigma)$ across $\sigma(g)$ identifies the equation above with
$j(b_\sigma a_\sigma^{-1})=g^{-1}\sigma(g)$, which says that $g$ changes
the trivial cocycle into $j(ba^{-1})$. The same $g$ thus works in both
directions. Equality of locally constant classes is equality of their
underlying algebraic classes, giving the ratio criterion for
$c=\mathtt{mapContinuousH1}\,j$.

Taking both arguments to be the identity shows that the kernel contains
the identity. Two kernel elements have equal images, so the criterion gives
closure under division, and `Subgroup.ofDiv` produces the subgroup $N$. In
$N$, membership of $x^{-1}y$ is equivalent to $c(x)=c(y)$ by commutativity
of the source. This both permits the lift of $c$ to the quotient by $N$ and
proves its injectivity. Choosing representatives of quotient elements gives
equality of the two ranges.
