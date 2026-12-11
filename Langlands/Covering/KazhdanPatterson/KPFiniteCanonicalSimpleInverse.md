# The finite simple inverse for the scalar quotient

The canonical scalar quotient divides the regularized intertwining value by
its shifted reciprocal Tate denominator. Let \(g\) lift a simple reflection,
and use \(g^{-1}\) for the reverse reflection on the Weyl-twisted datum with
permuted unramified parameters. Where both denominators are nonzero, the
forward quotient is the scalar value of a vector in the Weyl-twisted
principal series, and applying the reverse quotient to that vector gives
\(a^{-2}\) times the input scalar function. Here \(a\) is the local
conductor and Haar normalization scale, computed with the integer mass
\(\mu(\mathcal O_F)\).

The proof uses the cleared rank-one relation
`kpCanonicalCocycleAt_simpleSwap`. The product of the lifts is the identity,
whose canonical scalar map acts as the identity on the input. The two
normalization scales agree by Weyl transport of the root character. The
range statement for the canonical family supplies the vector for the forward
regularized value. Multiplying it by the reciprocal denominator gives the
vector for the forward quotient. Homogeneity of the reverse canonical map
allows the two denominators to cancel the factors in the cleared relation.
