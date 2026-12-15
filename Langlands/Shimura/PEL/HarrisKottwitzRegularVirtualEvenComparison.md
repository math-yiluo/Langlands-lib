# The even-degree comparison for regular virtual correction

Fix the Harris signature charts, the finite Weil transition, an unramified geometric chart, the period and a triple as in `HarrisKottwitzRegularVirtualCorrectionStatement`. Suppose the algebra is division and the triple is virtually admissible. For **every** reference $Z$ of the prescribed rational type, when $[E:\mathbb Q]n$ is even, `HarrisKottwitzRegularVirtualEvenComparisonStatement` asks for three simultaneous choices.

* A Dieudonné realization $\Delta$ over the residue closure.
* A rational change $b_0$ with a `RationalAwayFrame` for $Z$.
* A rational change $b_p$ giving `MatchesAtP` for $Z$ with $\Delta$ and the prescribed $\delta$.

Write $N_v(b)$ for `b.EvenAt L` at the completion $v$ with scalar $1$. The required relation is

$$N_p(b_p)\iff \bigl(N_p(b_0)\iff N_\infty(b_0)\bigr).$$

Thus the three tests have an even number of failures. The statement imposes no condition in odd degree.

This is a sufficient comparison for the product obstruction of Kottwitz, *Points on some Shimura varieties over finite fields* (1992), §15, Lemma 15.2, pp. 425–429, in the application of Lemma 18.1 on pp. 439–440. It comes from `VirtualReference.RationalAwayFrame.exists_differences`, which uses the rational away frame and these tests to produce compatible differences of even finite parity for the same $\Delta$. The implication from finite parity to correction is given by `harrisKottwitzRegularVirtualParityReduction`.
