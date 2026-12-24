# Exact product measure in exponential coordinates

For a product $p$ of $a:P\to Q$ and $b:Q\to S$ with result $c:P\to S$,
assume `a.NoCancellation b`. Let $e_w$ denote `w.expDomain` and let $m$
be the quotient product chart formed with the two complementary
representatives (`p.oppositeProduct`). For arbitrary additive Haar
measures $\mu,\eta$ on the two inversion spaces, `map_chart_expDomain`
gives

$$m_*((e_a)_*\mu\times(e_b)_*\eta)
   = (e_c\circ T)_*(\mu\times\eta),\qquad
 T(X,Y)=\operatorname{Ad}(b)X+Y.$$

In particular `measurePreserving_expDomain` transfers a measure
identity for the linear equivalence $T$ to the quotient chart. The
formula leaves the choice of additive Haar measures explicit.

The argument derives from the contraction criterion
`ContractingChart.measurePreserving_law`. For a splitting $T$ on which
the dilations act separately, conjugate the two coordinate projections
by $T$. These operators sum to the identity and commute with every
dilation. If multiplication of the two factors in the chart is bijective,
that criterion gives measure preservation after identifying the direct
sum with the target by $T$. This proves `measurePreserving_factor`.

Here `inversionSum_split` supplies the separate actions. Conjugation of
exponentials in the ambient unit group proves `chart_expDomain`, which
identifies multiplication with $m$ in exponential coordinates. The
bijection of quotient domains in `ArchimedeanProductEquiv` thus gives
the required bijectivity. Pushing the resulting measure equality through
the three exponential coordinates proves the formula.
