# The sharp decomposition at fixed infinitesimal character

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.6.3, pp. 1223–1225, sum the discrete terms of X.5.1 over
the spherical characters outside \(V\), keeping \(\nu\) fixed.
`Sharp.DiscreteTests.disc` forms this sum using `AdelicDiscreteModel.value`
at parameter zero, the unshifted operator of X.5.1, p. 1206.

Here \(V\) denotes the finite places displayed in the formula. The sharp
group acts at `places V`, which includes all infinite places. A test
`Represents` a tensor if its adelic kernel is a product of local functions
representing the specified invariant classes with the chosen level units
outside. `DiscreteTests` supplies a lift for each such tensor, identifies
the local units with the characteristic classes of the level subgroups,
and requires every pure representative to have the prescribed adelic class.

`SharpDiscreteStatement` assumes that the discrete model is realized on
a semi-finite spectrum, and that the full trace `traceAt` at \(\nu\) is
the pullback of a trace satisfying `Sharp.TraceAction`. In particular,
rational invariance on the enlarged test space is an input. No comparison
of projected traces at different levels is part of these hypotheses.

For \(V\) contained in a level satisfying X.6.3(1), the sum defining
\(\operatorname{tr}\pi^{V}_{\mathrm{disc},\nu}\) has finite support on
each pure representative. It agrees with the full trace there and depends
only on the tensor. A projected trace vanishes in the absence of an
extension to \(\mathcal C(V)\). When \(V\) itself satisfies (1), one has
\[
  \operatorname{tr}\pi^{V}_{\mathrm{disc},\nu}(f)
    =\sum_{\chi\in\mathcal C(V)}
      \operatorname{tr}\pi^{V}_{\mathrm{disc},\nu}(f^{\chi(V)}).
\]
Each term is unchanged on passing to \(U\supseteq V\) and inserting
the units projected at the corresponding components of \(\chi\).
