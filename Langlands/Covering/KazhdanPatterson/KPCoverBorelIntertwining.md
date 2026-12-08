# The standard Borel intertwining integral on the Kazhdan–Patterson cover

`kpStandardBorelIntertwiningIntegral` is the unnormalized quotient integral
for the standard Borel of \(\mathrm{GL}_r\) over a number field \(K\), evaluated
through the full Borel character coordinates. It uses the tame-level
restricted-product cocycle data, commutative coefficients killed by \(n>0\),
the canonical lift of the adelic radical, and the lift from a supplied
rational homomorphism.

The comparison theorem assumes that the local extensions are topological
groups, that the lifted levels are open at almost every place, that the
local projections are local homeomorphisms, and that the rational
homomorphism projects to the diagonal embedding. It takes an inducing
section and an additive Haar measure of covolume one on the adeles. The
scheme parameter twist equals the flat family of that section. Its Iwasawa
diagonal is unchanged on left multiplication by the lifted radical, so the
twist retains left invariance under the lifted radical.

The rational Weyl point lifts to the same permutation lift as in the
matrix integral. Conjugation of the lifted plus pattern by the inverse
permutation lands in the lifted radical. Hence the resulting function on
the full pattern is invariant under the adelic plus pattern and its value
on the rational quotient is independent of the representative. The
measure-preserving quotient comparison followed by the plus-minus
disintegration gives the integral on the minus pattern. Its allowed
coordinates are the inversion entries, and the canonical lift there agrees
with the column lift by compatibility. This gives
`kpStandardBorelIntertwiningIntegral_eq_borelIntertwiningIntegral`.

The quotient by the rational plus subgroup follows Mœglin–Waldspurger,
*Spectral Decomposition and Eisenstein Series*, II.1.6, pp. 87–88.
Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
§2.2, p. 191, use the full adelic plus quotient with Haar measure normalized
by rational covolume one. In the rational quotient the plus fiber has mass
one, so the left plus-invariant integrand reduces to the same integral in
the minus entries. Kazhdan–Patterson, *Metaplectic Forms*, II.1,
Proposition II.1.2, p. 110, gives the inversion-root integral for the Borel
section.
