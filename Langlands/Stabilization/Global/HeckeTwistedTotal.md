# Both orders of summation in twisted stabilization

`HeckeTwistedTotalStatement` compares the radius distributions of Arthur, *The endoscopic classification of representations*, §3.2, pp. 134–137, (3.2.3) and Hypothesis 3.2.1, with the spectral distributions of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.5.8, pp. 1216–1217, and X.8.1, p. 1241. The quadratic model uses Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §4.2, pp. 88–90, Hypothesis 4.2.1. The joint summability assertion with independently chosen representatives is a consequence of the comparison and its support bounds.

## The two choices of transfers

Assume `U.Conclusion` from [the comparison at each radius](HeckeFromMW.md), with the same spectral and geometric data `U`. Fix any of the resulting comparisons `A₀` and an ambient Hecke test \(f\). The MW test is \(A₀.e(f)\), with the same underlying function. The statement gives existence and then works with **any** two families of representatives.

* `Sources` chooses one matching MW test \(g_j\) for every elliptic datum \(j\). Each may have its own matching level. The transfer theorem for that source gives existence.
* `Matches` chooses a matching Hecke test \(y_{t,j}\) separately for every nonnegative radius \(t\) and every \(j\). Existence follows by taking representatives given by the identity at radius zero and using them at all radii.

In `source`, transfer gives a single Hecke representative for \(g_j\) aligned with the ordinary stable trace. Ordinary stable subtraction identifies its shell values and their sum. Stability at the quasisplit site allows replacement on each shell by \(y_{t,j}\). Thus `Result.rows` identifies each such value with the MW piece at \(t\), and sums them to the MW stable trace of \(g_j\).

## The joint sum

Write \(S_{j,t}\) for the ordinary residual at the source site, and \(I_t\) for `A₀.L t`. With \(\iota_j\) the coefficient of the twisted system, `entry` is the function
\[
 (j,t)\longmapsto \iota_j S_{j,t}(y_{t,j}).
\]
`joint` first sums the norms at each fixed datum using summability of its source trace series. Choose one level containing the ambient test. The support assertion of the identity at every radius kills all the terms outside the same finite set of data at that level. Thus the sum of the norms over the product is finite, without a common matching level for the \(g_j\).

The columns sum to \(I_t(f)\) by the twisted identity. These values sum to the ambient spectral trace of \(A₀.e(f)\) by its evaluation formula. Uniqueness of the sum therefore identifies the joint sum with that trace, which also equals `B.distribution` on this test. Summing first over radii and applying the coefficient identification gives the other order
\[
 \sum_j i(\widetilde G,G'_j)\operatorname{tr}_{j,\mathrm{st}}(g_j)
 =\sum_{t\geq 0} I_t(f).
\]
All the sums here are `HasSum` over the indicated index types. The argument uses the ordinary comparison, transfer and spectral hypotheses of `U` and the conclusions of the radius comparison. It does not require a new absolute convergence hypothesis on pairs of infinitesimal and spherical characters.
