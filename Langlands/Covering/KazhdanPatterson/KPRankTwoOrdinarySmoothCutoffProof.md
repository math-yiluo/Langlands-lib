# The ordinary smooth cutoff expansion

`kpRankTwoOrdinarySmoothCutoff` proves `KPRankTwoOrdinarySmoothCutoffStatement`. Use the compact subgroup, Iwasawa data and canonical height cutoffs of `kpRankTwoBorelSmooth` for the field. They work simultaneously for all the tests below.

Apply `ordinaryAction_smoothFactors` to the scaled test. For each pair of factors, apply the smooth Borel expansion to the first factor using its outside left invariance. This supplies tests realizing the Hecke words. Pair these with the second factor and sum their continuous diagonals to define $J$. The choice of word tests and hence of $J$ precedes the choice of the outside place where the discriminant is inserted.

For each place, the squared normalized discriminant distributes over this finite sum. `LineAsymptotic.finsetSum` adds the slopes word by word and sums the limits. These limits form a line trace by finite induction using the zero line trace and closure under subtraction twice. In particular the densities representing the limit work for all words at once.

For any word, `RealizesSectionWord.operator` identifies each modified first factor's action with the word operator times the original factor's action. Distributing left multiplication over the finite sum now presents the full word operator as a sum of products with adjoints. Apply `ordinaryCutoff_finite_period` using the given trace-class compression and the given single test presentation. This gives precisely the discrete cutoff trace plus $J$ at every radius. Neither the construction of $J$ nor its line asymptotic uses the existence of a single test presentation for all words.
