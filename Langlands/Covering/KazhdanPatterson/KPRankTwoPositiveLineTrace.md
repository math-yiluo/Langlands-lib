# Positive line traces and sums of autocorrelations

`PositiveLineTrace` represents the function on mixed exponent words by
unitary lines with integrable densities $d_i$ and a convergent series of
moments for each word. It requires $\lVert d_i(s)\rVert=\Re d_i(s)$
pointwise. Taking real parts of the empty-word identity gives
$$
  \sum_i\int_{\mathbb R}\lVert d_i(s)\rVert\,ds=\Re t([]).
$$
Thus a positive line trace is a `LineTrace`. It remains positive after
scaling by a nonnegative real constant.

`positiveLineTrace_hasSum` shows that positive line traces are closed under
sums converging at every word in the sense of `HasSum`. The lines may have
different index sets in different summands. Index all lines by the dependent
sum of these sets. Summability of the masses on this set follows by the
nonnegative series theorem applied to the empty-word identities. The
uniform bound on each fixed word from `unitaryLine_word_integrable` then
justifies recombining the moment series in this indexing.

Take a second countable compact Hausdorff abelian group with Haar
probability measure. Suppose `SplitCylinderAction` holds and each height
shift $r(w)$ is nonzero. This ensures the required nonzero frequency
$2\pi r(w)$ on every line at $w$. The scaled correlation against the initial
function has a positive line trace. Parseval on the real line times the
compact abelian group gives squared absolute values of the Fourier
coefficients of that function as densities. The word acts through the
unitary characters by `SplitCylinderAction.fourier`.
`SplitTranslationAction.positiveLineTrace` transports this result through
split quotient coordinates for a regular right-invariant quotient measure
whose height marginal is a nonnegative constant times Lebesgue measure
on integrable complex tests. Here the two translations at each place must
have opposite nonzero heights, $D(p(y_w))=-D(p(x_w))$ with $D(p(x_w))\ne 0$.
`positiveLineTrace_diagonalCorrelation` assumes the same opposite nonzero
degrees for the two diagonal shifts. It uses the compatible measure on the
rational diagonal quotient and `splitDegreeFactor` for that marginal. These are the autocorrelation cases
of the Fourier and quotient correlation formulas with positivity retained.
