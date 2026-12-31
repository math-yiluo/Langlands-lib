# Coordinates on product charts

For a scheme $X$ over $k$ and an affine parameter scheme $S$, `Grid` records
a pullback $Z$ of $X$ to $S$ and an identification of the ring of functions on
$S$ with a $k$-algebra $C$. For each affine open $U$ of $X$, `Grid.equiv`
identifies the ring of functions on its preimage in $Z$ with
$C\otimes_k\Gamma(U,\mathcal O_X)$. This follows by comparing the pushout
on sections of an affine pullback with the pushout defining the tensor product.

`onChart` denotes pullback of functions on preimages of an open in $X$. Its
composition and restriction formulas follow from functoriality of the maps
on sections. Evaluating the product identification on pure tensors gives
multiplication of the two pullbacks. `equiv_res` and `equiv_push` use that
formula and additivity to verify compatibility with restriction to smaller
affine opens and with change of affine parameter scheme, respectively.
