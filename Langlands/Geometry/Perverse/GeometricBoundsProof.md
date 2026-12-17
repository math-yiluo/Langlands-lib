# The middle bounds on the geometric fibre

`Langlands.Geometry.Perverse.geometricBounds` proves
[GeometricBoundsStatement](GeometricBounds.md). Let $X$ be separated
of finite type over a finite field $k$ of characteristic different from
$\ell$. Write $\pi:\bar X=X\times_k\bar k\to X$ for the projection.

## Detecting isomorphisms

The lemma `pullReflectsIsomorphisms` works for any surjection
$p:Y\to X$ of schemes with Noetherian underlying spaces. Pullback on
bounded constructible complexes inherits compatibility with shifts
(`pullCommShift`) and preservation of distinguished triangles
(`pullTriangulated`) from derived pullback. The shift comparison itself
works for arbitrary schemes.

Complete a morphism $f:K\to L$ to a distinguished triangle with third
object $C$. If $p^*f$ is an isomorphism, the pulled-back triangle gives
$p^*C=0$. For each $x\in X$, choose $y\in Y$ above it. For every degree
$i$ the stalk of $H^i(p^*C)$ at $y$ vanishes. By
[the pointwise comparison](IntegralSupportProof.md), the stalk of
$H^i(C)$ at $x$ vanishes too. Thus [geometric detection](GeometricDetectionProof.md)
gives $C=0$, and the original triangle shows that $f$ is an isomorphism.
The projection $\pi$ is surjective by base change from the surjection
$\operatorname{Spec}\bar k\to\operatorname{Spec}k$. Both schemes in
$\pi$ have Noetherian underlying spaces since they are of finite type
over their respective fields.

## Comparing the bounds

Every element of $\bar k$ is integral over $k$, and base change preserves
integral morphisms. Thus `integral_geometricProjection` applies even for
an infinite algebraic closure extension. Surjectivity and integrality
give the equivalence of upper bounds in every degree by
`le_pull_integral_iff`.

For each $K$, `geometricDualIso` constructs the composite
$$
\pi^*R\mathcal{H}om(K,\omega_X)
\simeq R\mathcal{H}om(\pi^*K,\pi^*\omega_X)
\simeq R\mathcal{H}om(\pi^*K,\omega_{\bar X}).
$$
The first arrow is `upperStarOfMapIhomIso` for the weakly étale map
$\pi$. The second applies `boundedConstructibleHom` in its second
variable to `geometricFiberDualizingComplexIso`.

Both fields are perfect, so [middle duality](MiddleDualityProof.md)
applies twice. The lower bound in degree $n$ on $K$ is equivalent to
the upper bound in degree $-n$ on $D_XK$. The upper comparison
transfers this condition to $\pi^*D_XK$. Invariance under the displayed
isomorphism transfers it to $D_{\bar X}(\pi^*K)$, where duality gives
the lower bound in degree $n$ on $\pi^*K$. Every step is reversible.
