# Bounds for integrable interval kernels

`IntervalGramTerm` describes a scalar contribution to an inner product of translates. For an interval parameter map $p$, its reordering $q$ by a block permutation, and a complex Haar-integrable kernel $K$ on the centre space, the entry at $(y,t)$ is

$$\int K(x)\,\overline{\chi_y(p(x))}\,\chi_t(q(x))\,dx,$$

where $\chi$ is `heightShiftCharacter`. `HasIntervalGramExpansion v A` asks for a common finite list of such terms for all pairs of translates, requiring `A` whenever a chart has a single interval. The form of the entry comes from applying one character multiplier to each argument of an inner product, conjugate-linear in the first argument.

`HasIntervalGramExpansion.bound` converts this assumption to `HasIntervalHeightBound`. The real parts of the parameters are fixed on each chart, so every character has constant modulus there. Integrability of $K$ justifies commuting the finite sums and the integral. The resulting product of the two exponential polynomials is bounded in absolute value by the sum of their squared moduli. These squares are bounded on each centre space by `HeightIntervalChart.translateSum_bound`. Each is integrated against the finite measure with density $|K|$ relative to additive Haar measure. Taking both orderings for each term gives a family indexed by two copies of the original finite type. Expanding the norm square by sesquilinearity and applying the triangle inequality gives the asserted bound. This argument assumes the integral formula for the entries and does not construct its kernels for Eisenstein packets.
