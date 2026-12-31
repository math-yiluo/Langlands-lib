# The diagonal character on the full even orthogonal Levi

For the standard Borel of the split complex group $\mathrm{SO}_{2m+2}$, the Levi consists of diagonal matrices by `evenBorel_levi_offDiag` and the scalar split description. Its elements commute. `evenLeviUnits` records their diagonal entries as units, and `evenLeviCharacter` evaluates a tuple $\chi$ on the first $m+1$ entries and multiplies the results. Continuity follows from `continuous_diagonalUnits` and `continuous_torusProduct`.

For the data $d_i$ of a character of $\mathbb C^\times$, its value on $\exp x$ for real $x$ is $\exp(2s_i x)$, where $s_i$ is the exponent. In `character_real_exp` this follows from the defining polar-coordinate formula by taking the logarithm of the positive real norm. A split Lie algebra element $X$ is diagonal by `evenBorel_scalar` and has real entries by `evenBorel_splitPart_im`. Use `toUnits_splitPartExp_diagonal` and the exponential of a finite sum to get

$$\chi(\exp X)=\exp\Big(\sum_i 2s_i X_{ii}\Big)=\exp(\nu_d(X)).$$

On the zero Levi the representation `ofCharacter` acts on $\mathbb C$ by the inducing character. Its operator trace equals that character by summation over an orthonormal basis of the one-dimensional space. Multiplying the two factors using `zeroLeviPart_mul_splitPartExp` proves `evenLeviCharacter_trace`.

For unitary tuples, the inducing actions are unitary by `norm_torusProduct`. Transport the equivalence to `evenFullBorel` by `evenPrincipalSeries_eq_fullBorel` and apply `conjugate_inducing_characters` with `specialFull_connected`. The conclusion `evenLeviCharacter_conjugate` compares the two product characters by a single special orthogonal conjugation of the full Levi.
