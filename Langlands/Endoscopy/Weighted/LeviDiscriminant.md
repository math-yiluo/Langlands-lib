# The discriminant of a Levi element along a parabolic decomposition

`LeviDiscriminantStatement` is the linear algebra behind the Jacobian
in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
p. 146. There, after the Iwasawa decomposition $x=luk$, the integral over
the unipotent radical $U_{Q_L}$ is transformed by
$u\mapsto N=u^{-1}Zu-Z$ onto $\mathfrak u_{Q_L}$, with $Z=l^{-1}a^{-1}X_{SC}al$.
The text records the factor
$|D^{L_{sc}}(X_{SC})|^{1/2}\,|D^{G_{SC}}(X_{SC})|^{-1/2}$ by which $du$ is
replaced by $dN$. The Jacobian of the map is
$|\det(\operatorname{ad} Z\mid\mathfrak u_{Q_L})|$, and this factor is its
reciprocal. The statement proves the identity that connects the two. It
also gives the invariance of discriminants under Lie algebra isomorphisms,
which moves from $Z$ back to $X_{SC}$.

`lieDiscriminant F y` is the determinant of $\operatorname{ad} y$ on the
quotient of the Lie algebra by the kernel of $\operatorname{ad}y$.
`lieDiscriminantFactor` is the square root of its normalized absolute
value. Both are defined in `Langlands.Endoscopy.Weighted.HyperspecialUnit`.

## First part: invariance

For Lie algebras $L_1,L_2$ over a field $F$, a Lie algebra equivalence
$\varphi:L_1\simeq L_2$ and $y\in L_1$,
$D^{L_2}(\varphi(y))=D^{L_1}(y)$. Applied to the adjoint action of a group
element, this shows that $D^{\mathfrak g}$ is invariant under conjugation.

## Second part: factorization

Let $\mathfrak g$ be a finite dimensional Lie algebra over a field $F$, and
$e:\mathfrak l\to\mathfrak g$ an injective Lie algebra map. The statement
takes

- two subspaces $\mathfrak n$ and $\bar{\mathfrak n}$ (`n` and `nBar`) with
  $\mathfrak g=e(\mathfrak l)\oplus\mathfrak n\oplus\bar{\mathfrak n}$,
  expressed as
  `IsCompl (LinearMap.range (e : 𝔩 →ₗ[F] 𝔤)) (n ⊔ nBar)` and
  `Disjoint n nBar`;
- an element $z\in\mathfrak l$ such that the centralizer of $e(z)$ in
  $\mathfrak g$ lies in $e(\mathfrak l)$: $[e(z),y]=0$ implies
  $y\in e(\mathfrak l)$;
- a bilinear form $B$ on $\mathfrak g$ for which $\operatorname{ad}e(z)$
  is skew, $B([e(z),a],b)=-B(a,[e(z),b])$ for all $a,b$, and whose
  restriction to $\mathfrak n\times\bar{\mathfrak n}$ is nondegenerate on
  both sides;
- the stability of $\mathfrak n$ and $\bar{\mathfrak n}$ under
  $\operatorname{ad}e(z)$. The hypothesis `hn` for $\mathfrak n$ is used to
  form the restriction $\operatorname{ad}e(z)|_{\mathfrak n}$ in the
  conclusion.

The first conclusion is the identity over $F$
$$
 D^{\mathfrak g}(e(z))=D^{\mathfrak l}(z)\,(-1)^{\dim\mathfrak n}\,
 \det(\operatorname{ad}e(z)\mid\mathfrak n)^2 .
$$
The second holds for every nonarchimedean local field structure on $F$:
$$
 |D^{\mathfrak g}(e(z))|^{1/2}=|D^{\mathfrak l}(z)|^{1/2}\,
 |\det(\operatorname{ad}e(z)\mid\mathfrak n)| ,
$$
with the absolute value `LocalField.residueNormalizedAbsoluteValue`. When
$D^{\mathfrak g}(e(z))\ne0$ this reads
$|\det(\operatorname{ad}e(z)\mid\mathfrak n)|^{-1}
=|D^{\mathfrak l}(z)|^{1/2}|D^{\mathfrak g}(e(z))|^{-1/2}$, the factor of
the text.

## Mathematical origin

With the decomposition stable under $\operatorname{ad}e(z)$ and the kernel
of $\operatorname{ad}e(z)$ inside $e(\mathfrak l)$, the quotient by the
kernel splits as the quotient of $\mathfrak l$ by the kernel of
$\operatorname{ad}z$ plus $\mathfrak n\oplus\bar{\mathfrak n}$. So the
discriminant is
$D^{\mathfrak l}(z)\det(\operatorname{ad}e(z)\mid\mathfrak n)
\det(\operatorname{ad}e(z)\mid\bar{\mathfrak n})$. The pairing identifies
$\bar{\mathfrak n}$ with the dual of $\mathfrak n$ and
$\operatorname{ad}e(z)\mid\bar{\mathfrak n}$ with minus the transpose of
$\operatorname{ad}e(z)\mid\mathfrak n$, so the last determinant is
$(-1)^{\dim\mathfrak n}\det(\operatorname{ad}e(z)\mid\mathfrak n)$.

In the intended application, $\mathfrak g$ is the Lie algebra of $G_{SC}$
and $\mathfrak l$ that of the Levi $L_{sc}$, with $e$ the inclusion. The
subspaces $\mathfrak n$ and $\bar{\mathfrak n}$ are the nilpotent radicals of
$Q_L$ and of the opposite parabolic, $B$ is a nondegenerate invariant
bilinear form, and $e(z)$ is the element $Z$ above. Its centralizer is a
Cartan subalgebra of the Levi Lie algebra. Realizing these hypotheses for
the groups of the text is not part of this statement.
