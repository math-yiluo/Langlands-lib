# Stable Lie integrals in tangent and section coordinates

`Langlands.Endoscopy.Weighted.LieSectionIntegralStatement` compares two
presentations of the stable orbital integral of a model lattice. It is a
derived statement about the definitions in `Weighted.GeometricLie`,
`Weighted.RationalLie` and `Ngo.LieOrbital`. It assumes
`Langlands.Ngo.LieSectionCoordinatesStatement`.

Let $F$ be a nonarchimedean local field, $G$ a connected reductive group
with the affine and finite type hypotheses in the declaration, and $M$ an
integral model over the valuation ring. Fix relative Lie schemes $V,W$ for
the model group and $G$, respectively. Take a Galois extension $L/F$ with a
Hausdorff ring topology inducing the given topology on $F$. The extension
need not be finite. All field and scheme data use the same universe.

For a rational tangent vector $x$, suppose a torus $J$ over $F$ is identified
as a group scheme with the stabilizer of `lieSectionEquiv W x` for the
adjoint action on $W$. The torus has the affine and locally finite type
instances specified in the statement. On the tangent side take the
$G(L)$-orbit of the extension of $x$. Assume that its Galois-fixed points
have finitely many classes under the fixed subgroup of $G(L)$. Choose
`LieClassPoints` for this orbit. For each class $c$ this gives a transporter,
whose endpoint descends to $p_c$ in the rational Lie algebra.

The statement gives finiteness of the analogous section classes. Then for
any Haar measure $dt$ on $J(F)$ and any Borel quotient measures $\nu_c$ as
below, it asserts

$$
 \sum_c \int_{G_{p_c}(F)\backslash G(F)}
    \mathbf 1_{\operatorname{lattice}(M)}(g^{-1}\cdot p_c)\,d\nu_c(g)
 = \operatorname{stableLieIntegral}(M,V,W,L,h,\operatorname{lieSectionEquiv}(W,x),j,dt).
$$

Here $h$ records the inducing property of the field embedding and $j$ the
stabilizer identification. Each $\nu_c$ must satisfy `IsCompatible` for the
mass-one model measure `groupHaar M` and the image of $dt$ under some
topological group isomorphism $J(F)\simeq G_{p_c}(F)$. The conclusion is
an equality of complex numbers with the Library's integral convention.
It has no discriminant factor or Arthur weight and asserts no separate
integrability result.

## Origin of the comparison

The vector scheme chart describes the geometric tangent kernel by the
sections of $W$ over $L$. It intertwines the adjoint actions and commutes
with coefficient automorphisms. Passing to fixed points in the orbit and
then to rational classes accounts for the finiteness assertion. The
coordinate premise identifies the rational Lie lattice with the integral
sections. The fixed group coordinates send $M(\mathcal O_F)$ to the
subgroup used by `lieGroupHaar`, so its mass is one on both sides.

The stabilizer identifications can differ by a topological automorphism
of $J(F)$. Such an automorphism preserves the compact open subgroup of
points whose successive residue-prime powers tend to one, hence preserves
Haar measure by uniqueness with a prescribed mass on that subgroup.
After a rational change of representative, transport of the quotient
integral formula therefore identifies the ordinary orbital integrals.
This is the comparison needed at the full Levi in
`PrescribedDiagrams.AllMeasures.LaurentHalfStatement`, where a separate
discriminant normalization enters the stable family. The module states the
comparison only.
