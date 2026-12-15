# The continuous diagonal as an Eisenstein sum

`LineExpansion` expresses the continuous diagonal of two canonical convolution rows using a countable Hilbert basis $b_j$ of the inducing space. Each vector is represented by an inducing form $v_j$ with a continuation $E_j$ on a domain containing the full imaginary axis. The compatible Haar measure on the Levi, coordinates and weight for the inducing space, positive scale $\kappa$, basis and continuations work for every pair of compactly supported continuous tests $f,g$.

Write $u_j(y,x)$ for `convolvedEisenstein` with test $f$, group element `y.out`, relative coordinate $x$ and continuation $E_j$. Write $v'_j(y,x)$ for the analogous value with test $g$. Then `scaledPair` gives the summands in the formula

$$
\operatorname{continuousDiagonal}(f,g,D)
 = \int_D \int \sum_j \frac{u_j(y,x)\overline{v'_j(y,x)}}{\kappa^2}
 \,\frac{d\sigma(x)}{2}\,d\mu(y),
$$

where $\sigma$ is `spectralMeasure 1` and $\mu$ is the canonical quotient measure. For each quotient point the series is summable for almost every parameter, and its sum is integrable in the parameter. The formula keeps the sum inside both integrals.

`lineExpansion` proves this from `LinePlancherel` under the radical, multiplication, positive matrix size, closed embedding and maximal compact hypotheses. It uses `lineWeylEnumeration` for the two conjugations and `exists_inducingBasis` for the basis. `exists_imaginary_eisensteinContinuation` applies separately to each representative, using meromorphic continuation, imaginary holomorphy and absolute convergence. The packet pairing at `y.out` then gives the coefficients via `ae_inner_row_eq_convolvedEisenstein`, since the class of `y.out` is $y$.

In `scaledPair_spec`, countability gives a common full-measure set for the two coefficient identities over all indices. Parseval's identity on this set gives the sum as the inner product of the two transformed rows. Reality and positivity of $\kappa$ allow cancellation of its square. The same equality holds almost everywhere for the half measure, so $L^2$ integrability of the rows gives integrability of the sum. Substitution in the diagonal identity of `LinePlancherel` proves the formula.
