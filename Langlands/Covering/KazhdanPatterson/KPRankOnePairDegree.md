# Rank-one pair polynomials and agreement on units

For irreducible admissible representations $\pi,\rho$ of $\mathrm{GL}_1(K)$ over a characteristic-zero nonarchimedean local field, `KPRankOnePairDegree` bounds the degree of the polynomial of $\pi$ paired with the smooth dual of $\rho$ by one. If the degree is positive, each element of determinant order zero acts on the two representation spaces through the same complex scalar.

`kpRankOnePairDegree` derives this from the Tate polynomial. After passage to the associated p-adic field, `GodementJacquet.exists_tateCharacterModel` realizes the representations as characters $\chi,\eta$ of the determinant. The kernel of the second character is open, so its entire dual is smooth and evaluation at one identifies this dual with the inverse character. Uniqueness and `isPadicPairLPolynomial_of_rankOneCharacterEquiv` therefore give the abelian polynomial of $\chi\eta^{-1}$.

That polynomial is one for positive conductor and has degree at most one for conductor zero. In the latter case the ratio is trivial on units. The kernel of the field order is the unit group, which gives exactly the equality of characters needed for the scalar actions. The two equivalences transport this equality back to the original carriers.
