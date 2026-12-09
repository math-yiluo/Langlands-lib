# Tempered operator bounds along the unitary boost

Let \(G\) be the Harris product of unitary groups with distinguished signature \((r+1,1)\). Use bi-invariant Haar measure on \(G\). For a jointly continuous unitary Hilbert action \(\pi\), suppose that the diagonal coefficients of vectors in a dense subspace belong to \(L^p(G)\) for every \(p>2\).

`harrisBallTemperedSandwichDecay` proves `HarrisBallTemperedSandwichDecayStatement` in the second countable setting. Given \(0<s<r+1\) and fixed continuous compactly supported tests \(f,g\), it bounds the operator norm of \(\pi(f)\pi(a_t)\pi(g)\) by \(B_{f,g,s}e^{-st}\) for \(t\ge0\), where \(a_t\) is `harrisBallBoost` and \(B_{f,g,s}\ge0\).

Apply `compactTemperedSandwichBound` to `harrisBallSphericalWeight` using Haar probability on the compact isotropy subgroup. Continuity, positivity, finiteness, inversion symmetry, the product formula, and the compact comparison bounds verify the weight hypotheses. The resulting bound is a finite multiple of the weight at \(a_t\). The estimate `harrisBallSphericalDecay` along the boost and passage from extended nonnegative reals to reals give the result.
