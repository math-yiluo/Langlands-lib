# Proof of the inertia image criterion

`descentRestriction` proves `DescentRestrictionStatement`. It gives the two
homomorphisms in the inertia comparison of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.6.4, printed
pp. 838–839 and the representative calculation in the proof of (4),
pp. 842–843 (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
Both maps take values in `LocalClasses`, the quotient of all local cochain
pairs by restricted total boundaries. The argument requires only pointwise
choices on inertia.

## The two maps

Restriction sends a lifted cycle $(t,s)$ to the class of
$(q\circ t\circ f,p(s))$. Every lifted boundary projects to a total
boundary, so restriction descends to the parameter group.

Write $D(y)=y\tau(y)^{-1}$ on the covering torus. For an eligible $a$,
choose $v(w)$ with $D(v(w))=\rho_w(a)a^{-1}$. The covering map sends
$[a]$ to the class of $(q\circ k\circ v,p(k(a)))$. Two choices of $v(w)$
differ by a $\tau$-fixed element and hence have identical images under
$q\circ k$. Applying this to the product of two choices proves
multiplicativity. For $a=D(y)$ take $v(w)=\rho_w(y)y^{-1}$. By equivariance
and compatibility with the twist, the projected pair is the restricted
boundary of $q(k(y))$. Thus `covering_map` factors through `FixedClasses`.

## From equality of classes to equality of coordinates

Suppose the restricted pair is the projected covering pair times the
restricted boundary of $b$. In `lift_change`, lift $b$ to $x$ with $q(x)=b$
and choose $y$ on the covering torus with $p(k(y))=p(x)$. The discrepancy
$z=k(y)x^{-1}$ lies in $\ker p$, so inertia fixes it. It follows that
$\sigma_{f(w)}(k(y))k(y)^{-1}=\sigma_{f(w)}(x)x^{-1}$.
Also $\theta(z)\in\ker p$ by `twist_preserves_kerP`. Indeed, the matrix
of $z$ commutes with every dual group element conjugated by the inverse
twist, so its twist commutes with every dual group element. Thus
$p(k(y)\theta(k(y))^{-1})=p(x\theta(x)^{-1})$. These equalities identify
the two boundary coordinates for $b$ with those for $q(k(y))$.

The lemma `representatives` now replaces the covering pair by

$$
 v'(w)=v(w)\rho_w(y)y^{-1},\qquad a'=aD(y).
$$

Commutation of $\rho_w$ and $\tau$ gives
$D(v'(w))=\rho_w(a')(a')^{-1}$. The factor $D(y)$ in the second entry
uses the coboundary on p. 838 and the differential on p. 839. Page 842
prints the factor $x_{sc}$ alone. As explained in `DescentInertia`, using
$y$ alone here would in general leave an extra factor
$\rho_w(\tau(y))\tau(y)^{-1}$ on the right of the lift equation.

The adjusted entries satisfy $p(s)=p(k(a'))$ and
$q(t(f(w)))=q(k(v'(w)))$ for every $w$. Conversely, any pair satisfying
the lift equation and these equalities exhibits an eligible element and
an image class. Finally `to_lift` applies `kerP` to $s k(a')^{-1}$ and
`kerQ` to $t(f(w))^{-1}k(v'(w))$. Their matrix images lie in the centre
and the connected fixed torus, respectively. Together with the supplied
normalizer lift $n(w)$, they give `InertiaLift` with correcting element $1$.
