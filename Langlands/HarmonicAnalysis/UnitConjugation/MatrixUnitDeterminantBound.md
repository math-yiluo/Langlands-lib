# Determinant and inverse entry-norm bounds

For a matrix of size `n` over an ultrametric field, an entry bound `R` gives a determinant norm bound `R^n` by the signed permutation expansion. For `R ≥ 1`, the same bound applies to the entries of the adjugate, since each such entry is the determinant of the matrix with a row replaced by a coordinate vector. Dividing the adjugate by the determinant bounds the inverse entry norm by `R^n / ‖det‖`.

Conversely, if the inverse has entry norm at most `R`, its determinant has norm at most `R^n`. The determinants of a unit and its inverse multiply to one, so the original determinant has norm at least `R⁻ⁿ`. These bounds give the determinant comparisons for descending a quantitative unit representative from a normed field extension, using the matrix-and-inverse norm in Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Part VIII §2.

`UltrametricMatrixUnitDeterminantBoundStatement` states the same formula with the ultrametric hypothesis on the field.
