# Inertia weights in the pinned average

The measure comparison in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §4.4, pp. 144–146, and the normalization in §5.3, p. 151,
motivate computing the factor attached to each twist. Here the hypotheses
are those of `PinnedStandardFamily`, including the specified standard
measures and the covering charts.

Fix a lift \(\phi\) of arithmetic Frobenius and let \(q\) be the size of
the residue field. For a torus \(T\), put
\[
 d_\phi(T)=|\ker(\phi-q\mid X^*(T)_I)|.
\]
For a refined class over a twist \(y\), write \(V_y\) for the lower
stabilizer torus and \(W_y\) for the upper one. `TwistTori.inertiaWeight`
is the complex number \(d_\phi(V_y)/d_\phi(W_y)\).

The projection exists for the chart's covering model and `chart_point`
identifies the projected translate with the chosen upper representative.
`stabilizerIsogeny` therefore applies to the two actual centralizers and the
central torus \(Z\). Its `order_ratio` computes the quotient
\(c(V_y)/(c(Z)c(W_y))\) of compact orders. The central torus has a reductive
integral model. `torsionOrder_of_model` uses splitting over the inertia fixed
field to show that inertia acts trivially on its geometric characters, hence
\(d_\phi(Z)=1\). This proves `ClassChart.inertia_quotient`. The two stabilizer
tori may be ramified.

`weight_inertia` identifies the resulting ratio with the weight already
computed using compact orders. `inertia_independent` proves independence
of the choices in `TwistTori` and the lift of arithmetic Frobenius.
`coefficient_inertia` and `transferred_inertia` give the mean over the
\(n\) twists and the transferred sum, respectively. In particular the
transferred sum is
\[
 \left(\frac1n\sum_y\frac{d_\phi(V_y)}{d_\phi(W_y)}\right)
 \mathcal O,
\]
where \(\mathcal O\) is the ordinary Lie sum of the compact datum. Comparison
between means for different nodes of the stable expansion requires further
information about the tori at those nodes.
