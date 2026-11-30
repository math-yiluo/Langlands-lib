# Beta-extension existence for a scalar stratum

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups*, Annals of Mathematics Studies 129 (1993), (2.4.2), (3.1.7)–(3.1.8),
(3.2.1) and (5.2.2)(i), printed pp. 65–66, 90–91, 98 and 166 (PDF pp. 77–78,
102–103, 110 and 178). The retained source `bushnell-kutzko-1993-admissible-dual-gln`
has SHA-256 `811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.

`betaExtension_exists_of_scalar` proves part (i) for a simple stratum with
`F[β] = F`. The critical exponent is bottom, which forces the defining
sequence to stop at the initial element. The centralizer lattice is the
whole order, so `H^1 = J^1 = U^1(𝔄)` and `J = U^0(𝔄)` by the terminal formulas.

The determinant condition on the simple character gives a character on
the determinant image of `H^1`. Divisibility of the complex units extends
it to the entire multiplicative group of `F[β]`. In the scalar case each
`F`-linear automorphism is `F[β]`-linear, so composition with the determinant
gives an ambient character. Its restriction to `J^1` agrees with the
simple character. The given nonzero map from the character line into `η`
is injective on the line and surjective by irreducibility. This gives the
required restriction equivalence on the original representation carrier.

At depth `n + 1`, multiplication by `β` carries the difference from one
into the first radical lattice. Its trace belongs to the scalar maximal
ideal, so the defining additive character and the extended character are
trivial there. This proves smoothness in the lattice-filtration definition.
Conjugation in the ambient group preserves the ambient character, so every
centralizer unit intertwines its restriction to `J`. Transport to a finite
basis gives the model required by the existence clause.
