# Normalized pairing for the twisted compact elliptic torus

The model has compact real torus $(S^1)^{m+1}$, involution $\theta$ inverting the last coordinate, differential $1-\theta$ and trivial rigidifying subgroup. This page gives a characterization in that model of the normalization suggested by Kaletha, arXiv:2210.02519v2, §5.2, and the character identity in Kaletha–Mezo, arXiv:2605.06922v1, Proposition 5.1.1. The application is to the elliptic torus in AGIKMS, arXiv:2410.13504v3, Appendix E.1. The arithmetic construction for general tori and the ambient packet correction are outside this statement.

## Three normalization conditions

Write $c(z,u)$ for the geometric comparison with signs $z$ and fixed circle coordinates $u$, and $a(s,n)$ for the class with signs $s$ and integral weights $n$ on the dual side. A pairing $P$ is a homomorphism from dual Weil cohomology to continuous complex characters of geometric cohomology. The conditions in `Normalized` express the following comparisons.

1. Pairing $a(s,0)$ with $c(z,u)$ gives $B(s,z)=\prod_{j\,\colon s_j=-1}z_j$. This uses the fixed dual signs and the order two Tate pairing on each compact torus factor.
2. On the geometric class of a norm $N(w)$ with trivial twist, $a(1,n)$ pairs by evaluating its angular cocycle at the complex arguments $w_i$ and multiplying over the fixed coordinates. Thus the product is $\prod_i(w_i/\bar w_i)^{n_i}$. The sign here follows Corollary 5.2.6 of Kaletha, since the negations in Fact 5.2.1 and Lemma 5.2.5 cancel.
3. The endomorphism of the complex that is trivial on the source and projects the target onto its fixed coordinates commutes with the differential, since that differential has image in the last coordinate. It sends $c(z,u)$ to $c(1,u)$ and its dual sends $a(s,n)$ to $a(1,n)$. Naturality for this endomorphism reads
   $$P(a(1,n),c(z,u))=P(a(s,n),c(1,u)).$$
   This condition controls a possible mixed contribution between the weights and geometric signs.

These are the specific compatibilities used to define the normalization in coordinates. No comparison with a separately constructed arithmetic pairing is assumed in the statement.

## Statement and calculation

`RealEllipticPairingStatement` asserts existence and uniqueness of a normalized pairing in every rank and perfection of any such pairing. Perfection means the Weil classes parametrize all continuous complex characters on the geometric side bijectively, every value has absolute value one, and each homomorphism from the Weil classes to the circle comes from a unique geometric class. On this last side the restriction to unitary characters matters when there are nonzero integral weights.

The module proves `normalized_iff`. Surjectivity of the norm and the projection condition evaluate the pure weights on any $c(z,u)$. Multiplying by the pure sign contribution gives the equivalent formula
$$
 P(a(s,n),c(z,u))=B(s,z)\prod_i u_i^{n_i}.
$$
With the algebraic classification of geometric classes this identifies the corresponding continuous character with `EllipticCohomology.fourier`.

For the opposite-component identity use the inverse parameter cocycle with the original dual signs, the inverse geometric cocycle with the original point, and the reciprocal of the pairing. By `EllipticWeil.normal_inverse` the dual input is the inverse frequency, since signs are self-inverse. The reciprocal then returns $B(z,s)\xi_b(t)$ for a nonnegative weight $b$ ending in zero. Consequently `MatchesPairing` is equivalent to `MatchesLabel`. The module proves that restoring the half sum gives the analogous formula with the original strictly decreasing positive weights and a final zero. Given the pairing and label statements, it obtains the matchings for all labels of a full orthogonal centralizer equipped with a torus comparison.
