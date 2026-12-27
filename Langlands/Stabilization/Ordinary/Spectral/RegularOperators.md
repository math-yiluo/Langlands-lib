# Regular limits from trace pairing estimates

The regular integral in `SpectralOperators.proper` is the ordinary
weighted character at additive height zero. See Arthur, *A stable
trace formula I*, §3, pp. 38–39, with the invariantization of §2,
pp. 26–27, (2.3). For the compound comparison of §6, pp. 88–89,
one needs a limit of the weighted characters before invariantization.
Here the parameter tends to zero through a regular set as in the
comparison with Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.4.6–8, pp. 1197–1200, especially the
proposition and remark on p. 1200. The following sufficient estimates
are an internal analytic criterion.

## An estimate at one frequency

For one test, `RegularOperators` records the weight \(W_z\) and
action \(S_z\) on a common complex Hilbert space. Write \(b(A,c)\)
for `HasTracePairingBound A c`. It requires trace class, \(c\ge0\),
and \(|\operatorname{tr}(UA)|\le\|U\|c\) for every bounded \(U\).
The condition `Approaches` requires \(W_z\to W\) in operator norm
and eventually \(b(S_z-S,\epsilon_z)\) with \(\epsilon_z\to0\).
For trace-class \(S\), choose \(C\) with \(b(S,C)\).
By additivity of the trace on trace-class operators,
\[
\begin{split}
 |\operatorname{tr}(W_z S_z)-\operatorname{tr}(WS)|
 &\le |\operatorname{tr}(W_z(S_z-S))|
       +|\operatorname{tr}((W_z-W)S)|\\
 &\le \|W_z\|\epsilon_z+\|W_z-W\|C .
\end{split}
\]
`trace_limit` squeezes the difference to zero.

## The frequency integral and the diagonal

`Contour` permits a different space at each frequency \(\xi\).
It requires `Approaches` almost everywhere and, eventually in \(z\),
strong measurability up to null sets of the scalar trace. For each
such nearby parameter one also needs, almost everywhere, a bound
\(b(S_z(\xi),c)\) with \(\|W_z(\xi)\|c\le B(\xi)\) for a common
integrable \(B\). `Contour.tendsto` applies dominated convergence
along a countably generated filter. The two orders of the eventual
and almost-everywhere quantifiers are kept separate.

`Presents` relates a scalar family to the ordinary operators for
\(M\le N\). For \(M<N\) the family eventually equals the contour
integral with limiting operators `D.op` and twist measure `D.dξ M`.
For \(M=N\) the limiting weight is the identity and the limiting
action is that of the inducing representation on the test transported
by `diagonalTest`. `Presents.tendsto` uses `proper_apply` in the first
case and `ordinaryTrace_apply` in the second.

`CompoundDescent.ofOperators` assumes the comparison on the Levi
interval, the test maps and their compatibility with the lower
orbital classes. On each test it assumes that the regular weighted
value eventually expands with the given finite coefficients and that
the corresponding scalar families satisfy `Presents` on the support.
The finite sum of their limits gives the `weighted` field of
`CompoundDescent`. Construction of these regular families and
verification of their estimates for a given group remain inputs.
