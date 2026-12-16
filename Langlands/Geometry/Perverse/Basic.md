# Middle perversity for constructible pro-étale complexes

`Langlands.Geometry.Perverse` uses the condensed ring of algebraic numbers over
$\mathbf Q_\ell$ on the small pro-étale site. For `X : Scheme.{u}` the ring
`coeff ℓ X` is `ProEtale.condensedRingObj (Profinite.padicAlgClRingObj ℓ) X`.
`Modules ℓ X` consists of module objects in sheaves of abelian groups of
universe `u + 1`. `Db ℓ X` is the full subcategory of the derived category
cut out by `ProEtale.boundedConstructible`, with morphisms in universe `u + 1`.
It uses the same coefficient ring and category as
`Langlands.Geometry.LambdaAdicRealization.Realized`. Boundedness refers to
ordinary cohomology, and constructibility of each cohomology sheaf means
`ProEtale.IsConstructibleModuleObject`.

`ordinary ℓ X i` takes the ordinary cohomology sheaf in degree $i$.
`stalk ℓ X x i` applies the package's `CondensedQbarGeometricEvaluation.fiber`
to that sheaf. This pulls back to the spectrum of an algebraic closure of
$\kappa(x)$ and evaluates there in `ModuleCat.{u + 1} (PadicAlgCl ℓ)`.
The point $x$ ranges over **all** scheme points. The condition `le ℓ X n K`
requires

$$
 i+\dim\overline{\{x\}}\le n
 \quad\text{whenever}\quad (\mathcal H^i K)_{\bar x}\ne0.
$$

The separate inequality $i\le n$ prevents truncating a negative dimension
bound to zero when converting it to a natural number. The second test uses
the topological Krull dimension of the closure as a subspace. At a generic
point of a component of dimension $d$ the last allowed degree at cut zero
is $-d$, and at a closed point it is zero.

`ge ℓ X n` is the right orthogonal to `le ℓ X (n - 1)` for derived morphisms.
This is the orthogonality characterization of the other half of a t-structure
in BBD 1.3.4. `heart` intersects the two bounds at zero and `Heart` gives the
corresponding full subcategory. All these definitions make sense independently
of truncation existence.

`MiddleTruncationStatement` asks for every $K$ and every integer $n$ for a
distinguished triangle $A\to K\to B\to A[1]$ with $A$ in `le ℓ X n` and
$B$ in `ge ℓ X (n + 1)`. All three objects are bounded constructible.
The triangle is tested in the ambient derived category, as appropriate for
a full triangulated subcategory. Here the base field is finite or an algebraic
closure of a finite field, $\ell$ is prime and different from the characteristic,
and $X$ is of finite type over the field (locally of finite type and quasi-compact).
There is no smoothness, equidimensionality or separatedness hypothesis.

## Sources and scope

Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
`provided-830095b3f7fe74814d46089e979bcae5137893f26af277d16110ec2fb4bcaf5f`,
SHA-256 `b1e10440e13cb6bf307f74030b577e0cf5056e41b35ca56640dc2f0d2109b9e0`.
Definition 1.3.1 and 1.3.4 (pp. 29–30) give the triangle and orthogonal
formulations. Sections 2.2.9–12 (pp. 69–71) give the setting and point test
for schemes, and 2.2.14, 2.2.18–19 (pp. 71, 73–74) describe passage to
adic coefficients. Formula (4.0.1) on p. 102 spells out the middle sign
in the separated setting of §4. The finite-type scope here uses §2.2.

The statement transposes that construction to the concrete pro-étale model
of `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` and
`WeilConjectures.AlgebraicGeometry.CondensedQbarCoefficientConstruction`
(commit `a25955cde4f85f67bef3149a6efc3efe20c22132`). BBD uses passage through
integral systems and finite coefficient extensions. This file states truncation
in the specified model. It proves neither existence nor a comparison of models,
and does not identify the orthogonal condition with a costalk test.
