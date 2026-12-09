# Coordinate derivative estimates

The polynomial differential operator `coordinateGermDifferential` substitutes
coordinate derivatives into a polynomial. The monomial `coordinateWordMonomial`
multiplies the variables listed by a finite word. The lemma
`eval_coordinateGermDifferential_ofFn` evaluates its operator at the base
point of a smooth germ. The proof inducts on the word and uses the recursion of
the iterated Fréchet derivative in its first direction. The finite amount of
smoothness used at each stage holds in a neighborhood of the base point, so the
induction gives an equality of germs.

Each polynomial monomial can be represented by a word that repeats each variable
according to its exponent. Its derivative order is the length of that word,
bounded by the polynomial's total degree. Summing the estimates for these words
against the absolute coefficients proves `norm_eval_coordinateGermDifferential_le`.

Conversely, `opNorm_le_card_mul_of_coordinate_bound` expands a multilinear map
by expressing each input as a sum of scalar multiples of coordinate vectors.
The product of the input norms bounds each product of coordinates. Summation over
the coordinate words then gives the operator norm bound.
