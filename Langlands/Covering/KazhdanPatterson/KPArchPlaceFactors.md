# Splitting off one archimedean height in rank two

`KPArchRadial.factors P` uses the real or complex chart `P` of an infinite place of a number field. In mixed coordinates, `readPlace` evaluates at this place. It is smooth and left inverse to `P.mixedInclusion 2`, by the two coordinate projection formulas in `ArchimedeanPlaceSplitting`. Apply the smooth radial retraction from `KPArchRadial` to that component and insert the result back at the same place. This gives the first factor $p(g)$. The second is $p(g)^{-1}g$. Smoothness of inversion and multiplication completes the `KPArchFactors` construction.

For $d$ the place multiplicity, `H` is $d$ times the local logarithmic height. Thus the local absolute value uses the squared modulus at a complex place. Inserting the diagonal translation of parameter $t/d$ shifts `H` by $t$. The height vanishes on the inserted local unitary group. Moreover, for each such $k$,
$$H(kg)=H(kp(g)).$$
Indeed, project both local products radially. The results agree by multiplicativity and idempotence, and projection preserves height.

`placeMass` integrates the squared modulus of the transform against the sections
$\exp((1/2-2\pi i s) H(kg))$ over $k$ with a Borel probability measure and $s$ with Lebesgue measure. `placeMass_unbounded` applies `KPArchFactors.heightMass_unbounded` with these explicit maps. For each fixed complementary bump the ratio of this mass to the square of the product test's $L^1$ norm is unbounded. This is a specialization of the height construction and makes no orbital integral identification.
