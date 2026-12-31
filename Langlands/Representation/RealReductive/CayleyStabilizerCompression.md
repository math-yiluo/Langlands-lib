# Orthogonal translates from a stabilizer bound

For a representation $\sigma$ of $G$, a subgroup $V$ and a linear isometry
$j$ into its space, `HasOrthogonalTranslates` requires the image of $j$
to be orthogonal to $\sigma(g)\operatorname{im}j$ whenever $g\notin V$.

## An intermediate constituent

Suppose $H,V$ are normal subgroups of $G$ and homomorphisms
$H\xrightarrow{p}K\xrightarrow{f}G$ compose to the inclusion of $H$, with
$f(K)\subset V$. Let $\sigma$ be irreducible unitary and let $\tau$ of $K$
and $\rho$ of $H$ be irreducible Hilbert representations embedded isometrically
in the respective pullbacks of $\sigma$ by $j$ and $b$. Suppose every bounded
operator intertwining $\rho$ with $h\mapsto\rho(aha^{-1})$ is zero whenever
$a\notin V$. Then `hasOrthogonalTranslates_of_disjoint` proves
`σ.HasOrthogonalTranslates V j`.

The argument extends the translated composite method of
`FiniteIndexScalarRecognition`. Suppose $T=j^*\sigma(g)j$ is nonzero for
$g\notin V$. Since $Tj^*$ is nonzero, irreducibility of $\sigma$ gives an
$x$ such that $B=j^*\sigma(x)b$ satisfies $TB\ne 0$. Irreducibility of
$\tau$ then gives $v\in K$ with $B^*\tau(v)TB\ne 0$. Both embedded
actions are unitary. Thus adjoints intertwine in the reverse direction.
In particular $B\rho(h)=\tau(p(xhx^{-1}))B$, and $T$ carries the action
at $p(h)$ to that at $p(ghg^{-1})$. Consequently the nonzero composite
intertwines $\rho$ with its conjugate by $x^{-1}f(v)gx$. This element
lies outside $V$ by normality, contradicting the hypothesis.

## Application to normalized induction

Let $P$ be a parabolic pair with zero Levi $M$ in a real reductive group $G$,
and let $U$ be normal in $G$ containing $G^\circ$. Suppose an irreducible
unitary coefficient $\sigma$ satisfies `P.HasComponentStabilizerBound σ U`,
the compact stabilizer condition of `ComponentExtensionCriterion` for a
connected discrete series parameter. For an irreducible constituent $\tau$
of the component coefficient, its embedding has orthogonal translates outside
$M\cap U$. Indeed `exists_disjoint_component_of_stabilizer` supplies the
smaller representation on $M^\circ$ in the preceding argument. The
intermediate group is the zero Levi of the component pair, which identifies
with $M\cap G^\circ$.

If $G$ has inner type, `IsComponentConstituent.exists_orthogonalTranslates`
constructs a $G^\circ$-equivariant linear isometry of the component induction
of $\tau$ into the full normalized induction of $\sigma$ at the same exponent.
Its image has orthogonal translates outside $U$. The proof induces the
embedding and its adjoint pointwise in the compact model. The inner product
identity and the compression vanishing lemma of `ParabolicCosetResolution`
transfer the orthogonality. The exponent can be arbitrary.
