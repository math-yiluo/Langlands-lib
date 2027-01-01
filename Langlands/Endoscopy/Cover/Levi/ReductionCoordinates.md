# Norm products on orbit coordinates

`ReductionCoordinatesStatement` gives the calculation before taking the
quotient in T. Kaletha, *On L-embeddings and double covers of tori over
local fields*, Amer. J. Math. **148** (2026), Construction 5.4.3, p. 1266,
and the character calculation in Proposition 5.4.6, pp. 1267–1268,
combined with Construction 5.1.5, pp. 1259–1260, as in (5.5.1), p. 1274
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

For `D.IsReduction E f π`, let $O$ run over signed source orbits, and
write $B=π(O)$ for `π.orbitImage O`. The definition `π.IsOrbitChoice r s`
chooses $a=r(O)$ in $O$ mapping to $b=B.\mathrm{out}$. If $O$ is symmetric
it also chooses an element $s(O)$ of the finite Galois group carrying
$O.\mathrm{out}$ to $a$. Such choices exist since $π$ is equivariant for
both actions and a symmetric signed orbit is a single Galois orbit.

For a lift $x$ with underlying point $t$, put $d_O=s(O)(x_O)$ on a
symmetric orbit and $d_O=\bar a(t)$ on an asymmetric orbit. The defining
formula for `D.reductionCoordinate E π r s x B` is

$$\prod_{O\, :\,π(O)=B} N_{F_{r(O)}/F_b}(d_O).$$

For a symmetric $b$, a symmetric $O$ contributes one ordinary orbit in
the fiber under the stabilizer of $b$. An asymmetric $O$ contributes a
pair of such orbits, interchanged by applying a flip of $b$ and then
negating. Choosing one $a$ in that signed orbit uses just one factor of
the product. Dividing it by its conjugate recovers the evaluations from
both members of the pair. For asymmetric $b$ all source orbits above it
are asymmetric and each contributes exactly one stabilizer orbit in the
fiber. In this case the product itself recovers the required evaluation.

The statement asserts the evaluation formula from the label sum (5.5.1)
and, for **each** choice, existence and uniqueness of the continuous
homomorphism on `lifts` given by this product and the map on rational
points. It also asserts that evaluating a character family after this map
gives exactly the orbit product of its inflation. This uses only
multiplicativity, Galois equivariance and inversion under negation on the
index fields. The source torus hypothesis supplies continuity of the label
evaluations. No reciprocity assumption enters this calculation. The
statement concerns the tuples themselves and does not identify the maps
for different choices before quotienting by the sign relations.
