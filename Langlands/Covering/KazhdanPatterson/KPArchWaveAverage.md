# Compact averaging for the one-place height section

`unitaryLaw P` transports the normalized Haar probability measure from the orthogonal or unitary subgroup of the local general linear group to the corresponding group of unitary matrices. The map simply takes the underlying matrix.

For fixed real $s$, write $B(k,g)$ for `kpHeightSection` at $(k,s)$ with the maps `compact P` and `H P`. The theorem `section_eq_wave` identifies it with the local wave evaluated at $k$ times the component of $g$ in the place chart. Write $S(h)$ for `spherical P s h`, the integral of $B(k,h)$ over $k$.

`spherical_pair` proves
$$ \int \overline{B(k,g)} B(k,gh)\,dk = S(h). $$
Indeed, the integrand is the right translate of `wavePair` by the local component of $g$. Apply `KIntegralInvariance.integral_mul_eq` or `ComplexKIntegralInvariance.integral_mul_eq`, using the corresponding modulus computation of `KPArchWave`. The change of measure follows from the integration formula for a pushforward. At the untranslated compact element the first wave is one because the height vanishes there. This yields the stated coefficient formula for the real and complex place multiplicities.
