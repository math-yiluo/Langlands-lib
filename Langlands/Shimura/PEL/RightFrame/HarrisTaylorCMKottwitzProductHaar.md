# Finite Haar normalization on the Harris quotient

The quotient of the Harris similitude group by the positive real scalars
has the product coordinates \(G_1 \times G(\mathbb A_f)\) used for the
Library's formulation of Kottwitz (1992), §4, equation (4.1), printed
p. 660. The rectangle identity in `IsProductHaar` encodes unit volume
on the open level subgroup for the finite Hecke coset sum.
`kottwitzFiniteHaar` uses `exists_kottwitzFiniteHaar` to recover a finite
factor from this package. The subtype records regularity and right
invariance for the finite adelic Borel measure, unit level volume, and
measure-preserving product coordinates with the specified real Haar measure.

The proof applies `productHaarNormalization` to the product coordinate
map. For a compact neighborhood \(B\) of the real identity, the product
measure assigns \(B \times J\) volume \(\mu_1(B)\mu_f(J)\), and the
rectangle identity assigns it volume \(\mu_1(B)\). Haar measure makes
\(\mu_1(B)\) positive and finite, so cancellation gives \(\mu_f(J)=1\).
