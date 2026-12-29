# The regular hull integral on the neutral quotient

`Twisted.twistedArthur` proves [TwistedArthurStatement](TwistedArthur.md).
The model is the equisingular integral of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2,
pp. 185–186, on the common regular locus. The proof uses the hull
convention of [ArthurWeight](../../Endoscopy/Weighted/ArthurWeight.md)
with the projection and Haar measure supplied by `ArthurData`. It does
not identify this convention with the value of a family at zero.

## Descent and convergence

For a common regular point $p$, `LeviCoordinates.centralizer_map_eq`
identifies its ambient rational centralizer with the image of the Levi
centralizer. In particular the neutral stabilizer used for the integral
lies in the Levi. Left multiplication by a Levi element translates all
projected negative Iwasawa heights by the same vector. Subtraction of
vertex zero therefore descends to the neutral left quotient, as in
`LocalParabolics.vertices`. Restricting to the twist-fixed parabolics
keeps the same subtraction even when the base vertex is outside the
restricted family. `weightTransport` with identity map and unit dilation
then shows that the translated hull at the chosen coset representative
has the volume of the original restricted hull at any representative.

The finitely many heights are simultaneously locally constant near each
group element. The pullback of the volume to the group is consequently
continuous. So is its product with the character-weighted orbit
restriction, which is identically zero if the character is nontrivial on
the neutral stabilizer. A nonzero product requires a nonzero test value
at the orbit point. The orbit map on the neutral quotient is proper by
`semisimpleOrbitProper`. Applying `orbitIntegrable` with the compact
support of the test gives absolute convergence. Multiplication of the
linear `weightedRestriction` by the volume is linear in the test.
`integrateForms` integrates this linear map, and scaling by the square
root of the ambient discriminant gives the required form.

## Change of height and support

For `D.HeightMatch H e c`, the negative heights for $H$ form exactly
the image of the fixed vertices under $(\log q)e$, where $q$ is the
residue cardinality. Equality of ranges suffices because the weight uses
a convex hull. Since $q>1$ and $dV_H=c\,e_*dV_D$, `weightTransport`
and translation invariance give the factor $c(\log q)^{\dim D.V}$.
The base chart identifies the ambient points, so the two integrals use
the same neutral quotient, measure, character and discriminant. Evaluating
the descended weight of `ParabolicHeights.semisimpleJ` at a coset
representative and pulling the constant outside the integral gives

$$
 H.\mathrm{raw}(p,f)=c(\log q)^{\dim_{\mathbb R} D.V}\,D.\mathrm{integral}(p,f).
$$

For Levi and ambient labels $P,Q$ and factor map $r$, take
$K=r^{-1}(Q(\operatorname{tsupport} f))$. It is compact by continuity
of $Q$ and the compact-preimage assumption on $r$. If the test is nonzero
at any conjugate of the ambient point, invariance of $Q$ and factorization
put $P(p)$ in $K$. Outside $K$ the whole orbit restriction vanishes.
The comparison above gives vanishing for every matching chart with the
same $K$. This is a parameter bound for the regular integral in the
support argument of vol. 2, VIII.1.9(2), p. 955. It does not assert a
compact bound for orbit representatives.
