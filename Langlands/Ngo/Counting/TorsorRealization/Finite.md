# A common finite field for the point and the cocycle

Let $k$ be a finite field, $\Omega$ its algebraic closure, and
$\Delta=\operatorname{Gal}(\Omega/k)$. For the realization of a twisted
point, `finite_data` produces one finite Galois subextension $L/k$, a
point over $L$ and values in $G(L)$ indexed by $\operatorname{Gal}(L/k)$.
Base change and restriction of automorphisms recover the given geometric
point $m$ and cocycle values $v(g)$.

## Fixed points

For an intermediate field $E$, `point_fixed` descends a geometric point
invariant under the fixing subgroup of $E$. By `Scheme.SpecToEquivOfField`
the point consists of a point $p$ of the scheme and an embedding
$\kappa(p)\to\Omega$. Invariance and injectivity of this description show
that postcomposition with any element of the fixing subgroup leaves the
embedding unchanged. The infinite Galois correspondence identifies the
fixed field with $E$, so the embedding factors through $E$. The resulting
map from $\operatorname{Spec}E$ is over $k$ by cancellation after extension
to $\Omega$. Indeed a field extension gives a flat surjection of spectra,
hence an epimorphism. `epi_geom` also supplies this epimorphism over the
base. This reasoning applies to both the scheme and the group scheme.

## A single fixing subgroup

`value_mul` translates the additive cohomology identity into
$v(gt)=v(g)\,g(v(t))$, which also implies $v(1)=1$. Local constancy at
$1$ and the normal neighborhood basis for the Krull topology give a finite
normal subextension $L$ such that $v$ is trivial on the kernel of
restriction $\rho:\Delta\to\operatorname{Gal}(L/k)$. The field $k$ is
perfect, so $L/k$ is Galois.

If $\rho(g)=\rho(t)$, applying the cocycle identity to $t(t^{-1}g)$
gives $v(g)=v(t)$. For $s\in\ker\rho$ we therefore have
$$s(v(g))=v(sg)=v(g),\qquad s(m)=v(s)\cdot s(m)=m.$$
Applying `point_fixed` to these points and choosing lifts along the
surjective restriction map gives the claimed finite data.

`cover_field` records that a finite extension gives an fppf cover, using
finite presentation of the finite type algebra over a field. `restrict_square`
expresses compatibility of the embedding into $\Omega$ with restriction of
automorphisms to a normal intermediate field.
