# Length of conjugators for elements with compact centralizer

`Langlands.RealReductive.CompactCentralizerLengthStatement R` is the following
geometric estimate. Write $σ$ for `R.cartanLength`. If $C$ is a compact subset
of $G$ and $Z_G(y)$ is compact for each $y\in C$, there is a number $B>0$
such that

$$σ(x)\le B(1+σ(x^{-1}yx))\qquad(y\in C,\ x\in G).$$

No regularity hypothesis is imposed. In particular, if the conjugates are
restricted to a fixed compact set, the conjugators lie in a bounded Cartan
length sublevel set, hence in a compact set by polar decomposition.

This is an internal estimate for the support and decay arguments in elliptic
orbital integration. Compare Harish-Chandra, *Discrete series for semisimple
Lie groups II*, Acta Math. 116 (1966), p. 33, in the proof of Lemma 23.
There compact support restricts the conjugator modulo a centralizer to a
compact set for parameters on a local slice. The linear rate here is an
additional assertion, motivated by the exponential growth of matrix norms
along noncompact polar rays. After moving the parameter into the maximal
compact, no nonzero such direction can commute with it, since the centralizer
is compact. This suggests obtaining a uniform rate by compactness of the set
of unit directions. This file states the estimate.
