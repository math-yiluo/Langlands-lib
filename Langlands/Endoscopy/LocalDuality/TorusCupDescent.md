# Descent of the torus evaluation cup

`torusCupDescent` proves `TorusCupDescentStatement` from `TorusCup`. For a
morphism $f:T\to U$ over a nonarchimedean local field $F$, the value on
$T$ of a pulled-back dual point at $y$ equals the value on $U$ at $f_*y$.
The two witnesses of `HasTorusValue` may use different finite Galois
splitting fields in the same separable closure $K$. For the identity
morphism this gives uniqueness whenever a value exists.

## One finite computation on geometric points

Write $G=\operatorname{Gal}(K/F)$ and use additive notation for points and
units. For an integral form $d$ on $X_*(T_K)$, `eval` gives a homomorphism
$D:T(K)\to K^\times$. It inverts `coefficientPointEquiv` and contracts the
cocharacter factor. On a pure tensor $x\otimes\nu$ the result is $d(\nu)x$.
`point_induction` reduces additive identities on points to pure tensors.
The lemmas `act_pure` and `push_pure` describe Galois action and application
of $f$ on these generators.

For a finite splitting field $E$, `lift_boundary` uses the bijective,
equivariant `cocharacterLattice.towerExtension` to transport the given
logarithm to a homomorphism $L:X_*(T_K)\to\mathbb C$. Restricting each
$g\in G$ to $E$ gives integral forms $b_g$ on the geometric lattice with
$$
b_g(g\nu)=L(\nu)-L(g\nu).
$$
The forms depend locally constantly on $g$ because restriction is continuous
and the finite Galois group is discrete. Write $B_g$ for evaluation of
$b_g$ on points.

`tower_eq` identifies the extension of cocharacters in the formula
`Kottwitz.relativeExtend_coefficientEvaluation_tmul` with `towerExtension`
by comparing the underlying group morphisms. Hence evaluation on a pure
tensor commutes with extending both factors to $K$. By tensor induction,
`lift_contract` identifies the inclusion of the finite contraction with
$B_g$ applied to the extended point.

The splitting map supplies a locally constant point cocycle $z$ on $G$.
`lift_cup` writes the translated value in the cup as the difference of
cocycle values at $gh$ and $g$, first at the finite level and then on
points. Thus `geometric` uses `exists_cocycle_relativeToContinuous_H2π`
to identify the inflated cocycle in `finiteInvariant` with
$$
(g,h)\longmapsto B_g(gz(h)).
$$
The same argument for $U$ gives a logarithm $M$, evaluations $C_g$ and a
point cocycle $t$.

## The difference is a continuous coboundary

Pullback of the dual point implies equality of the exponentials of $L$ and
$M\circ f_*$ on cocharacters. Since `periodExp` has kernel $\mathbb Z$,
`integer_diff` gives an integral form $d=L-M\circ f_*$. Let $D$ be its
evaluation on points. The boundary formula and equivariance of
postcomposition give `compare_pair` and `Boundary.cross`, respectively,
$$
B_g(gp)-C_g(f(gp))=gD(p)-D(gp),\qquad
C_{gh}(gu)=C_g(gu)+gC_h(u).
$$
Both identities follow on pure tensors by subtracting logarithm values.

Equality of the first cohomology classes gives, by `Quotient.exact` in
`rep_change`, a point $a\in U(K)$ with
$t(g)=-a+f(z(g))+ga$. In particular $g\mapsto ga$ is locally constant
because $z$ and $t$ are. The cochain
$$
q(g)=D(z(g))+C_g(ga)
$$
is therefore locally constant. Substitution of the two identities and
$z(gh)=z(g)+gz(h)$ gives the formula proved in `primitive`,
$$
B_g(gz(h))-C_g(gt(h))=gq(h)-q(gh)+q(g).
$$
`class_eq` applies `cohomologyπ_two_eq_zero_iff` to the difference. The
inflated classes have the same local invariant in $\mathbb Q/\mathbb Z$.
Finally `phase_unique` evaluates both `HasPhase` witnesses at the same
rational representative to conclude equality of the complex units.
