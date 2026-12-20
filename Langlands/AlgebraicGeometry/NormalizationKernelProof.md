# The affine group of lines framed on the normalization

`Langlands.AlgebraicGeometry.normalizationKernel` proves
`NormalizationKernelStatement`, the dimension assertion with the
representing group in Ngô §5.1, p. 90. Let $Y$ be a reduced projective
pure curve over an algebraically closed field $k$, and let $\xi:Z\to Y$
be its normalization. The proof constructs the group from finite algebras
and compares it with framed lines on families. All the supporting modules
below are in `NormalizationKernel`.

## The additive quotient

Write $Q=\operatorname{NormalizationDefectSections}(y,\xi)$ for the global
sections of the cokernel of the map on structure sheaves.
`GeometryChart` and `Geometry` prove `exists_geometry`. Properness gives
finite dimensionality of $Q$. One affine open containing the complement
of an isomorphism locus suffices to compute it. The rings of functions
on this open and its inverse image give an exact sequence of vector spaces
$$C\xrightarrow{f} D\xrightarrow{g} Q\longrightarrow 0.$$

`Conductor` divides $D$ by the largest ideal in the image of $f$. The
resulting algebra $B$ is finite dimensional by `finite_residue`. If $A$
is the image of $C$ in $B$, then `residue_dimension` gives
$$\dim_k Q+\dim_k A=\dim_k B.$$
After extension to any parameter algebra, reduction still detects whether
a function comes from downstairs. `Geometry` identifies these reductions
with maps on the affine opens of the products, compatibly with pullback.

## Constructing the group

`Complement` and `Slice` give a retraction $p:B\to A$ of vector spaces
such that every unit coset has a unique representative satisfying $p(u)=1$,
including after arbitrary scalar extension. `Coordinates` realizes these
representatives as the invertible locus in $1+\ker p$. This principal open
is defined by inverting the norm polynomial, which takes value one at the
identity. Transport of the group law on unit cosets gives an affine
commutative group scheme of finite type. `Slice.dim` computes its
topological Krull dimension as $\dim_k\ker p$.

## Identifying the functor

On an affine test, `Patch` and `Display` compare conductor units with
sections of the sheaf cokernel of the inclusion of units. The product of
lifts of a unit and its inverse descends to a function with residue one.
On its nonvanishing open the first lift represents the section, and
elsewhere the quotient is locally zero. The kernel consists exactly of
units coming from the lower conductor algebra.

`Generators` and `Surjectivity` prove that every quotient section arises
this way. For two framed lines with opposite classes, sections over the
affine open give functions upstairs generating the unit ideal for each
line. An auxiliary ideal allows the choice of two such functions whose
product descends with invertible lower residue. Rescaling one of the
functions makes that residue one.

`Comparison` combines these results with the framed-line classification
of `NormalizationUnitsProof` and the pullback calculation in `Transport`.
The comparison is natural on affine tests and takes multiplication to
tensor product. `Families` detects isomorphism on affine tests. `Universal`
uses `AffineTests.extend_tests` to obtain a unique classifying morphism
for each family over an arbitrary parameter scheme, with the universal
line chosen over the identity morphism of the group. The multiplication
law can likewise be checked on affine tests. Injectivity on functions
gives thinness by `NormalizationUnits.thin`.

Finally `Slice.dimension_add` gives $\dim_k\ker p+\dim_k A=\dim_k B$.
Cancelling the common summand with the additive quotient formula gives
$\dim_k\ker p=\dim_k Q=\operatorname{serreDelta}(y,\xi)$, as required.
