# Local approximation by algebraic points using étale coordinates

`Langlands.Stabilization.Geometric.localAlgebraicPointDensity` proves
`LocalAlgebraicPointDensityStatement`. The argument first works over a dense
subfield $F$ of a complete nontrivially normed field $K$.

## Openness and finite fibres

For a smooth map $A\to B$ of $F$-algebras, `isOpenMap_smoothRestriction`
shows that the restriction map

$$
\operatorname{Hom}_{F\text{-alg}}(B,K)\longrightarrow
\operatorname{Hom}_{F\text{-alg}}(A,K)
$$

is open in the evaluation topologies. Indeed, the associated map of spectra
is smooth. Apply `isOpenMap_completeFieldCoefficientSmoothPointMap` over $F$
with coefficients in $K$. On both affine schemes the scheme point topology
agrees with the affine one. The homeomorphisms
`spectrumAlgebraPointHomeomorph` identify the resulting map with restriction
by `affineRingPointEquiv_postcomp_ringTestMap`.

Suppose now that $A\to B$ is quasi-finite and $q:B\to K$ restricts to an
$F$-point $p:A\to F$ followed by the inclusion into $K$. Give $F$ its
$A$-algebra structure via $p$. The fibre $F\otimes_A B$ is finite as an
$F$-module by `Module.Finite.of_quasiFinite`, since $F$ is a field. The
induced $F$-algebra map from the fibre to $K$ sends $1\otimes b$ to $q(b)$.
Hence $q(b)$ is integral over $F$ for every $b$. This proves
`isIntegral_of_rationalRestriction`.

## Finding a point with algebraic values

For an étale algebra over $A=F[T_1,\ldots,T_n]$, restrict the nonempty
open set of points to $A$ and take the values on the generators. By
openness and `AlgPoint.polynomialPointHomeomorph`, the image is a nonempty
open subset of $K^n$. It meets $F^n$ by product density. Choose a lift in
the original open set. Its restriction to $A$ agrees with evaluation at
this rational tuple followed by $F\to K$, since the maps agree on all
generators. Étale maps are quasi-finite, so the fibre argument applies.
This is `exists_integral_etalePoint`.

For a smooth $F$-algebra $B$, `exists_integral_smoothPoint` starts with
any $q$ in the given nonempty open set. Apply
`Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial` at $\ker q$ to
find $f\notin\ker q$ with $B_f$ standard étale over a polynomial ring.
Restriction from $B_f$ to $B$ is continuous, and $q$ extends to $B_f$
because $q(f)$ is a unit. Thus the inverse image of the given open set is
open and nonempty. The preceding argument produces a point in this inverse
image, and restriction preserves integrality of the values.

## Comparison in the chosen algebraic closure

For a smooth affine scheme $X$ over $F$, `smooth_affineCoordinateRing` and
`affineSchemePointHomeomorph` let us apply the algebra argument to the
image of $W$. We obtain $x\in W$ whose coordinate values are integral over
$F$. The given `ClosureMap` yields $i:\overline F\to\overline K$ via
`Spec.homEquivAlgHom`. Compatibility with $F$ follows from the triangle
for `c.embed` and the scalar tower $F\to K\to\overline K$.

In `lift_integralPoint` compose evaluation at $x$ with $K\to\overline K$.
Each resulting value is integral over $F$ and its minimal polynomial splits
in $\overline F$. By `IsIntegral.mem_range_algHom_of_minpoly_splits` each
value belongs to the image of $i$. Restrict the codomain to this image
and use the inverse of `AlgEquiv.ofInjectiveField i` to obtain a single
$\overline F$-valued algebra map. This gives $y:\operatorname{Spec}\overline F\to X$
over $F$. Naturality of the affine point equivalence under change of
coefficients gives the required equality of morphisms over the comparison
field $\overline K$.

Finally, the proof specializes `exists_algebraicPoint` to each completion.
At an infinite place it uses density of the canonical map from the field
with the place's absolute value and the equivalence `WithAbs.equiv`.
At a finite place it uses the nontrivial norm from the valuation and
`HeightOneSpectrum.denseRange_algebraMap`. In both cases the resulting
topology is the given topology on `AtPlace F v`.
