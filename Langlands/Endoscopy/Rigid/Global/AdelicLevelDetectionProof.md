# Adelic detection for the finite rigid resolution

`AdelicLevel.detection` proves `AdelicLevel.DetectionStatement` for every
number field, choice of place embeddings and finite index. This is the
degree-two injectivity consequence of Kottwitz and Shelstad, *Foundations of
twisted endoscopy*, Astérisque 255 (1999), Lemma C.1.B, pp. 145–146
(`kottwitz-shelstad-1999-foundations-twisted-endoscopy`, PDF SHA-256
`1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`).
The proof constructs an adelic change directly. It needs only existence of
local changes at all places, with no compatibility assumed among the choices.

## Reducing to one cocycle

Take the componentwise ratio $(A,B)$ of the given cocycles $c,d$. The two
cocycle identities hold for the ratio by commutativity. Dividing the local
change equations by the corresponding components of $d$ gives the local
trivializations used in `AdelicLevelTransport`. Choose a common finite
quotient for the ratio and its translates by `Detection.exists_factors`.
At each place `Detection.coordinates` supplies the families $T_g(x),U(x)$
on this quotient, with the two change identities at every translate $x$.

## Gluing points of the two tori

Let $P_{v,x}(p)$ be the specialization at $v$ of $x\cdot p$. For a lattice
with action $\rho$, evaluation of $P_{v,x}(p)$ at $\rho(x)a$ equals geometric
evaluation of the unit $p(a)$ at $(v,x)$. In particular the maps $P_{v,x}$
are jointly injective by `GeometricAdeles.ext_units`.

`preserve` selects a finite list of adelic units by evaluating all translates
of the ratio components on bases of the two lattices, using quotient
representatives. The quotient kernel fixes both the points and the lattices,
hence also these units. `Interpolation.exists_glue` gives one family of
multiplicative maps $R_v$ fixing their specializations. Agreement on the
bases shows that postcomposition by $R_v$ fixes every $P_{v,x}(A(g,h))$
and $P_{v,x}(B(g))$.

For an equivariant family of points $z_v(x)$ on the quotient, `glue_points`
applies scalar interpolation to $z_v(x)(\rho(x)a)$ for each character $a$.
The twist by $\rho(x)$ cancels the inverse action on characters, giving the
required scalar equivariance. The interpolated units respect addition in
$a$ by joint injectivity, so they form a point $p$ satisfying
$P_{v,x}(p)=R_v\circ z_v(x)$.

## Checking the change

`assemble` applies this construction to $T_g$ and $U$ to get $t(g)$ and
$u$. Joint injectivity shows that $t$ factors through the finite quotient
in $g$, hence is continuous. Under $P_{v,x}$ the action of $g$ replaces
$x$ by $xg$. Postcomposition by $R_v$ commutes with the isogeny $\phi$,
which is precomposition on the character lattice. The two identities of
`Coordinates` therefore give, after applying every $P_{v,x}$,
\[
 A(g,h)t(gh)=t(g)\,(g\cdot t(h)),\qquad
 B(g)\,(g\cdot u)=\phi(t(g))u.
\]
Joint injectivity gives these equations adelically. Clearing the denominators
of the ratio gives both fields of `Change c d` expressing the cochain
identities. `Cocycle.toClass_eq_iff` now gives equality of classes.
