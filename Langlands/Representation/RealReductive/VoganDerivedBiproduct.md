# Finite direct sums under derived coinduction

`Comparison.plus` adds two cochain comparisons degree by degree. Adding the comparisons in two lifts between fixed derived presentations shows that the sum of the output maps lifts the sum of the inputs. Zero comparisons supply the zero lift, and induction extends additivity to finite sums.

For `Biproduct.derived`, fix presentations for the derived values of the whole module and its summands. Lift the inclusions and projections between these presentations. Composition and uniqueness of lifts of endomorphisms give $p_a j_a=1$ on each summand. Additivity and uniqueness give $\sum_a j_a p_a=1$ on the whole. For distinct $a,b$, the composite $j_a p_a j_b p_b$ lifts zero on the whole and is therefore zero. Composing this identity with $p_a$ on the left and $j_b$ on the right gives $p_a j_b=0$.

`Biproduct.cohomological` first applies the ordinary right adjoint result to the twisted input and then applies this derived result. All choices of presentations are allowed, in a common degree and with common carrier universes at each stage.
