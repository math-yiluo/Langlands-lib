# Exponential boundary terms with different cutoff speeds

A single change of a truncation parameter can give different changes of the normal coordinate at different faces. The decay parameter in the spectral equation is measured in that normal coordinate. Rescaling it along with the cutoff would change the spectral equation. `HasMovingThresholdExpansion` therefore records a nonnegative speed $v_j$ and a positive decay rate $d_{ji}$ separately for every threshold $q_j$ and row $i$.

For nonnegative displacements $a,c$, the assumed pairing of the tails at those cutoffs is

$$
\langle w_a(i),w_c(k)\rangle =
\sum_j\int_{v_j\max(a,c)}^\infty
 e^{-(d_{ji}+d_{jk})t}\langle b_{ji},b_{jk}\rangle\,dt.
$$

Boundary vectors for distinct indices $j$ are orthogonal. A nonzero $b_{ji}$ requires $s_i+d_{ji}^2=q_j$. The indices may distinguish faces even when their spectral thresholds coincide.

## Derivation

The proof uses the square-integrable exponential models of `ThresholdExpansion`. In each term the maximum of the two shifted cutoffs is the shifted maximum because the speed is nonnegative. At zero displacement the speeds disappear. Given an orthogonal splitting of the initial Gram matrix, `gram` gives the hypotheses of `ThresholdTailGram` for any such models.

For a finite linear combination with zero total boundary, orthogonality gives cancellation at each threshold. Expanding the squared norm of the strip as four pairings identifies it with the sum of the corresponding model strip norms squared. By `ExponentialTailStrip` each is at most $C_j(v_j a)^3$. Thus `strip_bound` has constant $\sum_j C_jv_j^3$, including stationary cutoffs. When a shift by $A|t|$ gives orthogonality to a subspace and its translate, this estimate gives an error of order $|t|^{3/2}$ in norm. `negligibleBoundary` verifies the resulting small-error condition used for displacement estimates.
