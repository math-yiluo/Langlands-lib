# The quadratic norm-one group scheme in SL₂

In `Langlands.Endoscopy.EllipticSL2`, let $F$ be a commutative ring,
$d\in F$, $E=F[\eta]/(\eta^2-d)$ and $A$ the object `CommRingCat.of F`.
`schemeTorus d` is `WeilGm.normOneCommGroupScheme A (Extension d)`. Its
underlying group scheme is the kernel `WeilGm.normOne A (Extension d)`.
`schemeEmbed d` maps this group scheme to `SpecialLinear.groupScheme (Fin 2) A`.
The formulas require no field hypothesis. The name `schemeTorus` anticipates
the case of a separable quadratic field extension and makes no torus claim for
a general parameter.

The convention comes from T. Kaletha, *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, §2.2, pp. 52–54, especially (2.2.1) on p. 53
(`singapore-endoscopy-beyond-2024`, PDF pp. 65–67, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).
For the nonsplit regular case the source uses the norm kernel in the
quadratic field and the matrix with $b$ above the diagonal. Page 54 explains
why transposition can change the rational conjugacy class. The extension to
arbitrary tests here follows from the [ring formulas](Matrix.md) and the
[Weil norm kernel](../../GroupScheme/Torus/WeilRestrictionNormOne.md).

## Coordinates and pullback

For any $F$-algebra $R$ write $d_R$ for the image of $d$.
`tensorCoordinates d R` interchanges the two tensor factors and uses
`QuadraticAlgebra.baseChangeEquiv`, identifying the image of the zero
coefficient with zero. It gives the ring isomorphism

$$
 E\otimes_F R \longrightarrow R[\eta]/(\eta^2-d_R),\qquad
 1\otimes a+\eta\otimes b\longmapsto a+\eta b.
$$

`tensorCoordinates_expand` computes this value and `tensor_expand` recovers
every tensor by injectivity. The determinant norm used by `tensorNorm` is
computed after the same interchange. Invariance of the norm under the
resulting $R$-algebra isomorphism proves `norm_tensorCoordinates`.
`tensorTorusEquiv` restricts the unit isomorphism to the two kernels via
`WeilGm.kernelModelEquiv`. Applying a coefficient map to the expansion proves
`tensorTorusEquiv_naturality`. `mapTorusOfEq` is `mapTorus` with the target
parameter identified along the supplied equality. Its real and imaginary
coordinates are the images of the original two coordinates.

For any scheme $X$ over $\operatorname{Spec}F$, `testRing X` is
$R=\Gamma(X,\mathcal O_X)$ with the structure map from $F$.
`schemePointsEquiv d X` composes `WeilGm.normOnePointsEquiv` with
`tensorTorusEquiv` to give a multiplicative equivalence with `Torus` at
$d_R$. `schemePointsEquiv_expand` identifies the underlying tensor of the
unit with $1\otimes a+\eta\otimes b$ for its output coordinates $(a,b)$.
`schemePointsEquiv_naturality` identifies restriction along any test
morphism with pullback of the two functions, using the naturality of the
Weil norm kernel. This includes nonaffine and nonreduced tests.

## The representation

Multiplication by $a+\eta b$ has columns $(a,d_R b)^t$ and $(b,a)^t$ in
the ordered basis $(\eta,1)$. The [special linear point equivalence](../../GroupScheme/SpecialLinear.md)
transports `embed` to maps of points. Pullback acts entrywise, so the maps
are natural and `homOfPoints` gives the group-scheme morphism.
`pointsEquiv_schemeEmbed` computes it as `embed` in the quadratic coordinates.
In particular `schemeEmbed_matrix` sends a point with the specified tensor
expansion to

$$
 \begin{pmatrix} a & b \\ d_R b & a \end{pmatrix}.
$$

Its first row recovers both functions, giving `mono_schemeEmbed`.
On an affine test, `affineTorusEquiv` transports the coordinates through
`Corepresented.affineSectionsAlgEquiv`. `affinePointsEquiv_schemeEmbed`
computes the same matrix over the test algebra itself. Naturality of affine
matrix points and injectivity of `embed` give `affineTorusEquiv_naturality`
for every algebra map, including field extensions where $d$ becomes square.

On the base scheme `rationalTorusEquiv` uses the canonical isomorphism
$\Gamma(\operatorname{Spec} F)\simeq F$ on the two coordinates.
`rationalMatrixEquiv_schemeEmbed` transports the image under
`SpecialLinear.Root.rationalMatrixEquiv` to exactly `embed d`.
`rationalSection d z` is the image of the section corresponding to $z$.
`rationalMatrixEquiv_rationalSection` and `pointsEquiv_rationalSection`
compute its rational matrix and its restriction to any test by scalar
extension, using the two inverse maps of `Scheme.ΓSpecIso`.
