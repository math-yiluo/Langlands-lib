# Central representatives on a twisted arc

`Langlands.Ngo.Local.twistedArcCentre` proves
[`TwistedArcCentreStatement`](TwistedArcCentre.md) with
[`GeometricArcCentreStatement`](GeometricArcCentre.md) as its split input.
Let $c$ be the twisted characteristic over $q\colon\operatorname{Spec} R\to S$
and let $J$ be the pullback of the twisted Kostant centralizer at $c$.
Choose the split coordinate $x$ of $c$ using surjectivity of `splitBaseFrame`
in the given frame $s$. For the split centralizer $H$ pulled back along $x$,
`K.sectionGroupIso s x` gives an isomorphism $i\colon H\simeq J$ over $R$.
The structure map of $H$ factors through this isomorphism and the smooth
affine structure map of $J$, so it is smooth and affine as well.

The structure map of $x$ is $q$ followed by the map from $S$ to
$\operatorname{Spec} k$. It therefore factors through the given map
$l\colon\operatorname{Spec} R\to\operatorname{Spec} F$, with the same
$F$-point splitting $l$. Apply the split input using the adjoint action and
the characteristic map and Kostant section of $K$. For each
$\psi\colon L.X/Q(L)\to F^\times$ this supplies a section $z_\psi$ of $H$.
Take $i(z_\psi)$ as the corresponding section of $J$.

## Reduction

Write $r_H$ and $r_J$ for reduction to the specified $F$-fibre followed by
projection to the quotient of rational points by the rational points of the
identity component. The lemma `reductionComponent_transport` gives
$$
r_J(i(z))=\bar i(r_H(z)),
$$
where $\bar i$ is `rationalComponentEquiv` for the base change of $i$ to $F$.
Indeed, `baseChangeSectionHom_naturality` identifies the two reduced
sections, and the induced equivalence sends a class to the class of the
image. For any target class $y$, choose $\psi$ with
$r_H(z_\psi)=\bar i^{-1}(y)$ by split surjectivity. The equality then gives
$r_J(i(z_\psi))=y$.

## Projection and character values

By [`sectionGroupIso_projection`](../KostantSectionProjection.md), the
ambient map of $i(z_\psi)$ in the inverse frame equals the split projection
of $z_\psi$. The split input identifies this projection with the pullback
along $l$ of the central image of a torus point $t\in T(F)$. The same point
witnesses centrality in $G$ and the formula $m(t)=\psi([e(m)])$ for every
character $m$ of the pinned torus $T$.
