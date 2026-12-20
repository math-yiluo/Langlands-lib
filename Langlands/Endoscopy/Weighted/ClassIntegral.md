# The integral expansion at one surviving class

This is a conditional form of the calculation in J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–147, with the
indices used for the matching classes in §5.4. The component order is
cleared as in `ClassDescent.IntegralExpansion`. The real Haar measures
and the coefficients of the different faces are those of the given Lie
rows.

## One covering orbit

`LieSumData.FaceData` fixes a Levi point at index $i$ and its image $z$
in the covering Lie algebra. It records the quotient Iwasawa formula,
unit mass of the compact factor, equivariance, the lattice splitting
and volume on the nilradical, the substitution in the unipotent integral,
and the factorization of the weight through the Levi component. The
substitution has multiplier $|D^L(X_i)|^{1/2}/|D^H(z)|^{1/2}$, with $H$
the covering group. The weight uses the same real Haar measure on both
sides. `FaceData.term` substitutes the point and lattice equalities
and applies `leviDescent` with those data.

`LieDescentRow.Faces` collects this information for every row $L$, with
a common quotient measure on the orbit of $z$. Its weight is the sum
of the hull volumes multiplied by the row scalars. `Faces.integral`
multiplies the sum by the orbit test, integrates term by term using the
stated integrability, and applies `FaceData.term` to each summand. The
ambient square root of the discriminant is included just once.

## One original rational class

`ClassDescent.IntegralData` fixes the realization of the original integral,
its restriction to $G$ (the centralizer), and the projection to $H$.
In particular it requires the support and lattice tests, compatibility
of the group measures and of the transported subgroup measures, and
integrability on the restricted quotient. The inclusion of the rational
Levi factors through $G$. Its preimage of the covering image, the
stabilizer and the generation hypothesis specify the covering classes.
Projection must be equivariant and injective on the orbit. Each covering
point is the projection after applying the inverse transporter. The
normalization is `CentralProjection.NormalizedHaar` on the two quotient
measures, with the same transporter. The remaining inputs identify the
discriminant factors and express the original weight pointwise on the
cover as the sum of the face weights.

Under these data and `InducedRegular.Comparison`, `ClassIntegralStatement`
states the equality for $y,x$ in `ClassDescent.IntegralExpansion`.
The character at each transporter multiplies the entire inner sum,
whose index in row $L$ is `C.classes y L ⟨x,c⟩`. This is the combination
of the restriction in `ClassRestrictionStatement`, the orbit decomposition
in `RefinedUnitStatement` with `chartStabilizer` and `normalizedHaar`,
and `Faces.integral`. The file proves the two face calculations. It
states the combined comparison and does not construct the geometric
data for any particular unramified group.
