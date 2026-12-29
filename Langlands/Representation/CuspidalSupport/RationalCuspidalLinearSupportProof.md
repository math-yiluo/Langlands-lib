# Vector-valued support from ordinary Jacquet vanishing

`Langlands.CuspidalSupport.GeneralCoefficients.rationalCuspidalLinearSupport`
proves `RationalCuspidalLinearSupportStatement` for commutative rings and
arbitrary modules, with no restriction on the characteristic of the local
field. The two intended cases of $L$ are a smooth functional and a normalized
average with invertible denominators. See Henniart and Vignéras,
arXiv:2010.06462v3, §3.3, pp. 8–10 and §4.1, Definition 4.1 and Proposition
4.10(ii), pp. 15–16. The argument uses the Cartan geometry of the Library.

## The standard tests

`vanishing_iff_standard` needs only a field as base. For an index omitting a
simple root, `standardParabolic_ne_top_of_ne_univ` and
`range_ne_top_iff_not_isIso` show that the represented standard parabolic
is proper. The geometric recognition of its radical and
`standard_unipotent_pointImage` then specialize the hypothesis. Conversely,
`Plancherel.properRationalRadicalStandardization` conjugates the given
radical to a proper standard one. Its membership test identifies this
subgroup with the image under the inner automorphism, so
`Jacquet.coinvariants_conj_subsingleton_iff` transports vanishing. All
quotients here are the ordinary coinvariants. If the simple system is empty
there are no proper standard indices.

## A bound for two sets of translates

Write $J$ for an open subgroup under which $L$ is invariant and $K_v$ for
one fixing $v$. For $a,b$ in the two compact sets of outer factors,
`compact_translate_pairing_bound` uses
`JacquetCartanDatum.exists_finset_inv_mul_mem` on the inverse of the first
set and on the second set. It gives finitely many $c,d$ such that for each
$a,b$ one may arrange $c^{-1}a^{-1}\in J$ and $d^{-1}b\in K_v$. Thus
$$L\rho(a)=L\rho(c^{-1}),\qquad \rho(b)v=\rho(d)v.$$
The first map is invariant under $cJc^{-1}$. Each translated vector belongs
to the ordinary relation submodule at every proper index since its image in
the quotient is zero. Apply
`IsCartanLatticeModel.exists_coefficient_pairing_bound` to each pair and
take a common integer upper bound on this finite range. This step uses no
finite-dimensionality of the target or of the fixed spaces.

## Compactness in the quotient

Choose a maximal split torus and generic cocharacter. The theorem
`jointSpecialCompactBasisExistence` supplies a compact subgroup $K$ and the
basis for `isCartanLatticeModel_dominantUniformizer`.
`rationalPositiveCartanCover` writes an element as $k_1 f e(y) k_2$, with
$k_i\in K$, $f$ in a finite centralizer set $S$, and $e(y)$ a uniformizer
power with nonnegative simple-root coordinates. Commuting $f$ with $e(y)$
puts the expression in the order of the pairing bound. On the nonzero locus
all these coordinates therefore lie between zero and a single integer $B$.

For the quotient map $q$ by the full group center,
`cartanDetectionModulo_center` and `CartanDetectionModulo.finite_bounded_image`
show that the possible $q(e(y))$ lie in a finite set $E$. Hence the
projected support is contained in the compact set $q(K)q(S)E q(K)$.
`isClosed_projected_orbit_support` makes it closed. Indeed if $q(g)$ lies
outside it, the open neighborhood $q(gK_v)$ also misses it, since any
nonzero value over $q(gk)$ could be moved by right multiplication by
$k^{-1}$ to one over $q(g)$. This proves compactness of the image itself.
