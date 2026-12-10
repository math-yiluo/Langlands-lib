# Derivatives in the separate factors of a finite product

For smooth scalar functions \(f_b\) on open subsets of real normed spaces
\(E_b\), consider their product \(x\mapsto\prod_b f_b(x_b)\). Each
direction in an iterated derivative is taken from some \(E_b\) and
embedded in the product by setting the other coordinates to zero.
`iteratedFDeriv_pi_product_of_sigma` identifies the result with a product
of derivatives of the \(f_b\) in the directions belonging to each factor.
The enumerations of the full family and the separate families can be
chosen independently.

`iteratedFDerivAlongList` evaluates an iterated Fréchet derivative on the
directions in a list. Induction on this list reduces the factorization to
the product rule, where the direction from \(E_b\) annihilates each
coordinate projection except the projection to \(E_b\). Filtering the
list tracks the directions assigned to each factor. Symmetry of smooth
iterated derivatives allows these lists to be replaced by the chosen
enumerations.
