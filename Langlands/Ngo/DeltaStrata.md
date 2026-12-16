# Geometric defect and the underlying parameter space

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §§5.6.1–2 and 5.6.5–6, pp. 100–101, starts with the defect of a
geometric parameter in the generically regular semisimple locus. The defect
of a pointed parameter is the value at its image. To use the resulting
level sets as subsets of schemes, including their nonclosed points, one
needs a comparison between different geometric lifts.

All names below are in `Langlands.Ngo`. For a scheme $A$,
`GeometricDeltaFunction A` assigns a natural number $D(K,a)$ to each map
$a:\operatorname{Spec}K\to A$ with $K$ algebraically closed.
`DeltaExtensionInvariant A D` requires this number to be unchanged by
precomposition with a morphism of spectra of algebraically closed fields.
`deltaAtPoint A D` evaluates at the canonical geometric point
`componentCountGeometricPoint x` from
`Langlands.AlgebraicGeometry.SchemeFiberGeometry`, given by an algebraic
closure of $\kappa(x)$.

For any $\delta:|A|\to\mathbb N$, `deltaStratum δ d` is its level set
$\delta^{-1}(d)$. `pointedAnisotropicDeltaStratum p δ d` is the inverse
image of this set by $p:P\to A$. The intended $p$ is the projection from
the pointed anisotropic open, and the definition works for any morphism.

`DeltaGeometricPointStatement` formulates the following comparison under
extension invariance. Take $\delta$ to be `deltaAtPoint A D`.

* A scheme point $x$ lies in level $d$ precisely when it has a geometric
  lift $a$ with $D(K,a)=d$.
* Every geometric lift of $x$ gives $\delta(x)$.
* A geometric point $b$ of $P$ lies over level $d$ precisely when
  $D(K,p\circ b)=d$.

The comparison is derived from factorization of a lift through the chosen
algebraic closure of the residue field. The extension invariance of the
specific Hitchin defect and its semicontinuity are separate mathematical
questions.
