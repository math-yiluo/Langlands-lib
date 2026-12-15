# Reordering and separating a summand in the gamma product

`Langlands.Endoscopy.Parameter.PairProduct` proves the independence of order used in the first line of the proof of Proposition 4.5.2 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), for nonarchimedean parameters. `QuadraticWeilLift.pairProduct` is the product of the pairwise gamma quotients as a function of the complex argument.

`prod_Ioi_perm` works in any commutative monoid. Fill the lower triangle and diagonal with ones and simultaneously permute both indices. Group the ordered pairs with their reverses to recover the upper triangular product. The two orientations give the same factor by symmetry, and exactly one orientation contributes for each pair of distinct indices. This avoids any assumption of cancellation. The argument also handles repeated summands, which have distinct indices.

`pairProduct_perm` uses `pairRatio_comm` to obtain equality of functions. `pairProduct_independent` allows a simultaneous change of lift, additive character and measure. `pairProduct_last` and `pairSum_last` split the last row and column off the upper triangle, isolating the cross terms of a distinguished summand in both the product and the signed L-order sum. These steps precede the comparison with the packet scalar.
