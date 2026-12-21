# Comparing the two strings of weights

`initialLambda_of_blocks` deduces `InitialLambdaStatement` from `BlockLambdaStatement`. Use twice the exponent as the weight. The two shifted blocks give the lists $2y,2y-2,\ldots,0$ and $0,-2,\ldots,-2y$. Splitting the list for the old length $2y+1$ after its first $y$ terms gives the same multiset once the old length-one block supplies the extra zero. This includes $y=0$.

Multiset addition and `initialRest_add` give the equality of weights for all selected classes at once, with the Weil class retained in every entry. The dependent sum of the finite weight sets indexes the expanded family. Matching the two multisets by `exists_equiv_of_map_univ_eq` gives the order required by `BlockLambdaStatement`, even with repeated entries. Inverting the resulting intertwiner gives the asserted orientation.

`initialLambda` applies this result to `blockLambda`.
