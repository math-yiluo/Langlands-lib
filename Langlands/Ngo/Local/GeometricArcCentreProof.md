# Central sections over a geometric extension

`Langlands.Ngo.Local.geometricArcCentre` proves
[`GeometricArcCentreStatement`](GeometricArcCentre.md). The split pinning
is defined over $k$. The sections are indexed using the identified root
datum $D$ and an algebraically closed extension $K/k$.

## Specializing the centre map

Write $C$ for the characteristic base with structure map $p_C$, $J$ for
the regular centralizer and $a:\operatorname{Spec}R\to C$ for the given
map. Put $H=a^*J$, assumed smooth and affine. Let $s$ be the point defined
by $R\to K$ and $l:\operatorname{Spec}K\to\operatorname{Spec}k$ the
field extension. Since $p_C\circ a=l\circ u$ and $u\circ s=\mathrm{id}$,
the specialization $a\circ s$ is a $K$-point of $C$ over $k$.

`schemeTheoreticCenterExistence` supplies the centre $z:Z\to G$.
Its closed immersion into the smooth group $G$ makes $Z$ locally of finite
type over $k$. With the good characteristic, adjoint action, characteristic
map and Kostant section hypotheses,
[`kostantCentralizerComponents`](../KostantCentralizerComponentsProof.md)
supplies a map $f:Z_C\to J$ whose composite with $i:J\to G_C$ is $z_C$.
At $a\circ s$ its pullback is surjective on connected components.

## Sections and their projections

`sections_with_projection` first applies
[`geometric_reduction`](GeometricCentralReduction.md) to $f$. The resulting
sections indexed by $Z(K)$ meet every class in the quotient of $(s^*H)(K)$
by its identity-component points. Precomposing with the surjection from
[`exists_geometric_centre`](GeometricCentrePoints.md) preserves this property.

Explicitly, write $Q(D)$ for the integral root span in $D.X$ and
$e_X$ for `e.weightEquiv`. For a character $\psi:D.X/Q(D)\to K^\times$,
the parametrization gives $x_\psi\in Z(K)$ and $t_\psi\in T(K)$ with
$z(x_\psi)=i_T(t_\psi)$ for the pinned torus inclusion $i_T:T\to G$.
Let $v_\psi:\operatorname{Spec}R\to J$ correspond to the section via
`baseChangeBasePointsEquiv`. Then $v_\psi=f\circ(x_\psi\circ u,a)$.
Projecting $i\circ f=z_C$ to $G$ gives the first formula below, and the
choice of $t_\psi$ gives the second.

$$
\operatorname{pr}_G\circ i\circ v_\psi=i_T\circ t_\psi\circ u,
\qquad m(t_\psi)=\psi\bigl(e_X(m)\bmod Q(D)\bigr)
\quad(m\in X^*(T)).
$$

In particular the projected section comes from a central $K$-point of the
original group. The character formula uses the identification of root data
before taking the quotient.
