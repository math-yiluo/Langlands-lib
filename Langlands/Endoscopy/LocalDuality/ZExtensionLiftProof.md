# Lifting two classes through one z-extension

`Langlands.Endoscopy.LocalDuality.zExtensionLift` proves
[`ZExtensionLiftStatement`](ZExtensionLift.md). It assumes
[`RegularZExtensionStatement`](RegularKernel.md). For a connected reductive
$G/F$, a separable closure $K/F$ and two classes in `SchemeH1 F K G`, the
conclusion gives a single z-extension $p:H\to G$ whose map on continuous
first cohomology has both classes in its image. The proof works in arbitrary
characteristic.

## A common field and a common kernel

Choose locally constant cocycles representing the two classes. Each takes the
value $1$ at the identity by the cocycle law. The intersection of the two
fibres of $1$ is open and contains the identity. By the neighbourhood basis
for the Krull topology, it contains the subgroup fixing some finite Galois
subfield $D/F$ of $K$.

The premise gives an auxiliary torus $S$. In `splitting_overfield`,
`torusFiniteGaloisSplitting` supplies a finite Galois splitting field $L/F$
for $S$. Embed $L$ in $K$ and take the compositum $E$ of its image with $D$.
This is finite Galois over $F$, splits $S$ and still has both cocycles trivial
on its fixing subgroup. Apply the premise at $E$ to obtain one z-extension
with kernel $Z$ satisfying `HasRegularBasis F E Z`. Write $\Gamma=\operatorname{Gal}(E/F)$.

## Lifting over the finite extension

For either representative, `GaloisCocycleFiniteRecovery.value_mul` and
`extend_value` give a cocycle $a$ on $\Gamma$ with values in $G(E)$ whose
inflation recovers the representative pointwise. This uses affineness of
$G$ and triviality on $\operatorname{Gal}(K/E)$.

In `lift_values`, `zExtensionPointSurjectivity` supplies lifts $u(g)\in H(E)$
of the individual values $a(g)$. The inclusion $i:Z(E)\to H(E)$ is injective
because the subgroup is closed. Its image is central and equals the kernel
of $p$ on $E$-points by the subgroup functor equality in the fppf quotient.
Both maps commute with the Galois action by associativity of composition.
Thus `CentralCocycleLift` gives a defect $c$ with

$$
i(c(g,h))u(gh)=u(g)\,g(u(h)),
\qquad c(sg,h)c(s,g)=s(c(g,h))c(s,gh).
$$

## Removing the defect

Let $\chi_{t,i}$ be the regular basis of $X^*(Z_E)$, so that
$t\chi_{1,i}=\chi_{t,i}$. Evaluation on these characters identifies $Z(E)$
with all families of units indexed by $\Gamma\times I$. To prove this,
`basis_bijective` extends a prescribed family by $\mathbb Z$-linearity and
uses `EquivariantCharacterValueDescent.exists_characterValue_eq` to realize
the resulting homomorphism. Agreement on the basis gives agreement on all
characters, which separate points of a split torus.

Put $e_i(x)=\chi_{1,i}(x)$. The transport formula `ev_conjugate` gives

$$
e_i(t^{-1}x)=t^{-1}\big(\chi_{t,i}(x)\big),
$$

where $t^{-1}x$ denotes the Galois action. Hence the coordinates
$\Phi(x)(s,i)=e_i(sx)$ also give a bijection. Indeed, to prescribe $f(s,i)$,
assign $t(f(t^{-1},i))$ to $\chi_{t,i}$. The action in these coordinates is
right translation in $s$.

This is exactly the hypothesis of `regular_coboundary`. Choose $b(g)$ by
$\Phi(b(g))(s,i)=e_i(c(s,g))$. Applying $e_i$ to the defect identity at
$(s,g,h)$ gives, in every coordinate,

$$
\Phi\big(g(b(h))b(g)\big)(s,i)=\Phi\big(c(g,h)b(gh)\big)(s,i).
$$

Injectivity gives the coboundary equation. The correction lemma
`CentralCocycleLift.exists_cocycle_lift_of_isMulCoboundary₂` now yields the
crossed cocycle $g\mapsto i(b(g))^{-1}u(g)$ lifting $a$. This computation
requires no division by the order of the Galois group.

Finally `lift_class` restricts automorphisms to $E$ and extends the lifted
points to $K$. `GaloisPoint.relativeExtend_conjugate` gives the cocycle law.
The restriction map is continuous with discrete finite target, so the lift
is locally constant. Projection commutes with extension of points, giving
equality with the original representative before passing to classes.
Applying this construction twice with the same $E$ and $p$ proves the two
range memberships.
