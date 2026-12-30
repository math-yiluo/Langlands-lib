# Regular reflections in the moving factor of a staged induction

`ArthurInnerStatement` gives the inner operator comparison needed in the
stage maps of the co-tempered scalar argument. It specializes the tensor
slice comparison to normalized induction in stages, in the setting of the
inner reflection of `StageDescentStatement`.

Let $X$ be a `StageView` whose outer Levi is identified with $J\times H$.
The first induction is from the whole of $J$ with representation $\rho$,
and the second is the normalized induction $Q$ on $H$. The map
`X.firstTop` evaluates the first induced factor at one. Write $j$ for
the inclusion of $H$ through the chosen identification of the Levi.

Suppose the two operators $a,b$ have `ArthurAction` models $A,B$ and
$b$ commutes with the $H$ action. `StageView.RegularFactor` requires that
the first parabolic lie in the outer parabolic and that the outer half
modulus be trivial on the moving factor. The two evaluations in Arthur
coordinates must agree with the direct and moving section values via
fixed changes of inducing carriers. Together with the product structure
these changes identify the first inducing space with the tensor product
of $\rho$ and the second inducing space.

`ArthurAction.Restriction` asks that $j$ carry the compact subgroup,
parabolic and radical into their ambient counterparts and that the
unramified directions agree on projected parabolic elements. It also
specifies the parabolic correction to the Weyl representative, the
compatibility of the measures and factors on the two lines, and the
Levi and extension identities on inducing vectors.

The conclusion is that for every section $f$ and every $x$ the value of
`X.firstTop` on $af$ is $(1\otimes b)$ applied to its value on $f$ at
$x$. This criterion leaves the indicated subgroup, coordinate and
normalization comparisons as hypotheses.
