# Integral toral conjugation of Levi representatives

For a local Lie family $U$ and parameter $b$, write $x_c$ for the
rational Levi representative of a class $c$. At a rational Levi point
$n$, `LocalLieFamily.leviTranslate` is $\operatorname{Ad}(n^{-1})x_c$.
Its image in the ambient Lie algebra is the translate used in the
Iwasawa integral, by equivariance of the differential. Given a toral
representative $Z$ of $b$, each such translate admits a geometric
diagonalization at $Z$ by transport of the diagonalization of $x_c$.

For any rational Levi vector $x$ with such a diagonalization,
`LocalLevi.Diagonalizes.discriminant` identifies its Lie discriminant
after extension to the separable closure with
$$
  \prod_{j\in S} Z(\alpha_j).
$$
Indeed, extend the Lie algebra, conjugate to the pinned torus, and
apply `GeometricLie.discriminant_toral`. The Levi root index
equivalence reindexes the product. If every factor has order zero,
so does the product, and the extension valuation on the base field
then gives order zero for the rational discriminant.

Suppose the pinning data are integral and all Levi root values have
order zero. Whenever the ambient image of a translate lies in the Lie
lattice, `Diagonalizes.integral` supplies a diagonalizer whose ambient
image preserves the geometric lattice. Carry its toral tangent across
the isomorphism of pinned tori. Compatibility of the character
lattices gives the prescribed ambient coordinates, and the commutative
square of torus inclusions identifies the ambient Lie vector. The
inverse diagonalizer still preserves the lattice and carries this
toral vector to the translate. This proves `integralToralConjugates`.

Finally assume an invariant frame, relative rank one, a transverse root
$i$ outside $S$ and a rational value $Z(\alpha_i)$. For any complex
class coefficients $\chi$, `LocalLieFamily.value_of_transverse` gives
$$
 U.\mathrm{family}.\mathrm{value}(b,\chi)
 =\|\operatorname{pr}_{\mathrm{fixedFlat}(S)}(\alpha_i^\vee)\|
 (1-q^{-1})\,U.\mathrm{localBlock}(b,\chi).\mathrm{mass},
$$
where the frame realizes the coroot in the Euclidean space and $q$ is
the residue cardinality. This is `value_of_integralToralConjugates`
applied with the conjugation property just proved.
