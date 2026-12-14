# Single Artin–Hasse factors and Teichmüller relations

`TeichmullerRelation p s x` says that the sum of the Teichmüller lifts of the finite family indexed by `s` vanishes in the Witt ring. This condition is useful for describing the norm of an Artin–Hasse factor after scaling its variable by roots of unity. It persists under a ring map and common scaling by multiplicativity of the Teichmüller lift and functoriality of Witt vectors.

For a relation, `prod_piece` shows that the product of the series $E_p(x_i X)$ equals one. In degree $n$ we can replace the product by the Witt product truncated at index $n$, using the addition formula of `ArtinHasseWittProduct` successively and the single Teichmüller factor calculation of `ArtinHasseConstant`. The Witt vector in this product is zero. When each $x_i$ is nilpotent, the factors are polynomials, so we may evaluate the identity at one. This proves `prod_value`.

For $d>0$, `coord_piece` computes the positive Artin–Hasse coordinates of $E_p(x X^d)$. Induction on the approximation index shows that the approximation is one until degree $d$ and is the whole factor from then on. Thus only coordinate $d$ can be nonzero, and it equals $x$. This calculation uses the recursive extraction of `ArtinHasseProjection`.
