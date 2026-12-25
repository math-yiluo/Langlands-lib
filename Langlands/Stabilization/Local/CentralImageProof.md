# The central cocycle and its independence of choices

`Langlands.Stabilization.Local.CentralImage.centralize` proves
`CentralImage.Statement`, with no hypotheses beyond those of the
statement. This is the cohomological step of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, X.9,
pp. 1252–1253. Write $d$ for `DualTwist.reduced`, $p$ for the projection
$\widehat T\to\widehat T/Z(\widehat G)$ onto `TwistedTerms.Second` and
$g(t)$ for the action of $\sigma(q(g))$ on the dual torus.

## Existence

For a representative $(u,b)$ choose $t$ with $p(t)=b$. The pair equation
`Cocycle.compat`, $g(b)=b\,p(d(u(g)))$, puts
$$
a(g)=d(u(g))\,t/g(t)
$$
in the dual centre. The homomorphism $d$ is continuous because its source
carries the quotient topology and $t\mapsto t/\widehat\theta(t)$ is
continuous. The map $g\mapsto g(t)$ is continuous because $\Gamma$ is
discrete and $q$ is continuous. Evaluation in each character coordinate
then gives the continuity required by `MW.centralCocycles`. The cocycle
equation follows from the equivariance of $d$ (`reduced_action`, from
`TwistedTerms.difference_action`) by cancelling $g(t)$ between $a(g)$ and
$g(a(h))$; the private lemma `corrected_law` is this identity in a
commutative group.

## Uniqueness

`same_class` restates equality in `MW.CentralH1`: two central cocycles
have the same class exactly when their quotient is $c\,g(c)^{-1}$ for one
$c$ in the dual centre, which is the coboundary of `MW.centralBoundaries`.

For equivalent representatives, `WeilLocalization.Equivalent` gives $v$
with $u'(g)=v^{-1}u(g)g(v)$ and $b'=b\,p(d(v))$. If $t'$ lifts $b'$ then
$c=t'/(t\,d(v))$ is central by the second of these equations. Direct
multiplication (`change_lift`) gives $a'(g)/a(g)=c\,g(c)^{-1}$, so the two
central classes agree. Any two classes satisfying `Image` therefore
coincide, and together with existence this gives exactly one.

## Restriction

Pulling back $(u,b)$ along $j$ by `Cocycle.pull` retains $b$ and $t$ and
gives the pullback of $a$ by the same formula. If another central
representative of the class is chosen, the element of the centre that
witnesses the coboundary relation over $W$ witnesses it after restriction
to $L$.
