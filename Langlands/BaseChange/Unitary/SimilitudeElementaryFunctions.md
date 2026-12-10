# Regular elementary matching for unramified unitary similitudes

`SimilitudeElementaryParameter` records two diagonal cocharacter values
\(t=\varpi^\tau\) and \(u=\varpi^\upsilon\) at the same base uniformizer,
with \(N_\sigma(u)=t\) after scalar extension. The upper simple-root pairing
is \(w_i-w_{i+1}\), so the exponents are weakly decreasing and conjugation
contracts the upper block radical. The Levi blocks consist of consecutive
equal exponents and agree under scalar extension. The strict
subdomain `IsRegular` is used for trace separation. Weak positivity also
allows elementary tests with larger Levis.

`ElementaryLeviLevel` presents the two Levi levels as fixed points of a
common large group with continuous Frobenius. `KottwitzLevel` expresses
Frobenius stability and surjectivity of the two Lang maps on its level,
as in Labesse, p. 520. The two topological group identifications respect
scalar extension and the cyclic action and pull back the fixed levels
to \(K_F\cap M_t(F)\) and \(K_L\cap M_t(L)\).

The presentation includes block-diagonal matrix charts and a multiplier
chart on the large group. On upper fixed points these agree with the
actual upper Levi matrices and multiplier under injective scalar extension.
They express the geometric compatibility of the completed unramified
Levi construction, allowing separate coefficient fields for the factors.
Conjugation by a Lang witness preserves the multiplier and the component
characteristic polynomials. The chart matrices commute with the elementary
parameter because it is scalar on each Levi block. For regular elements,
conjugacy over the upper coefficient fields follows from the descended
characteristic-polynomial equality. The resulting conjugator induces
the same centralizer transport as the large group witness, since two
conjugators differ by an element of the commutative regular centralizer.
`HasElementaryIwahori` supplies a factorized compact open subgroup
with the same Levi intersection as the saturation level in each group.

`elementaryFunction` and `twistedElementaryFunction` are the indicators of
\(\{k^{-1}mtk\}\) and \(\{k^{-1}mu\sigma(k)\}\), divided by the volume of the
respective saturation level. The base and extension ambient Haar measures
give their hyperspecials volume one. Openness of the two saturations is an
explicit input to the Schwartz–Bruhat construction.

`UnramifiedSimilitudeRegularElementaryMatching` asserts `RegularStableMatching`
for the two functions. It uses the finite ordinary and twisted stable fibres,
associated torus measures, and off-norm vanishing of that predicate. The
source reduces supported regular orbital integrals to those of the units in
\(M_t\). In the antidiagonal unitary model, the paired Levi blocks give
general linear factors and the remaining block gives a smaller similitude
group, with a free multiplier torus if the middle block is absent.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed pp. 520–522,
particularly Lemmas 1–2 and Proposition 3 on p. 521.
`labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
