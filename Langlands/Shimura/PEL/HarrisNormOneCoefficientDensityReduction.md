# Orbital density of a discrete-series coefficient from its vanishing form

This module proves `HarrisNormOneCoefficientDensityReductionStatement`: the
theorem `harrisNormOneCoefficientDensity_of_orbitalVanishing` shows that
`HarrisNormOneCoefficientOrbitalVanishingStatement` implies
`HarrisNormOneCoefficientDensityStatement` for the Harris norm-one group
$G_1=\{|\nu|=1\}$, at the universe parameters `u v w h` of both statements.

## Proof

Fix the data of `HarrisNormOneCoefficientDensityStatement`: a central
character $\chi$, a Haar measure $\mu$ on $G_1$, a discrete series $P_0$ with
central character $\chi^{-1}$ and a normalized inverse coefficient
$b(g)=d\,\langle x,P_0(g^{-1})x\rangle$, then a regular semisimple $\gamma$, a
number $c$ and measures $O$. The goal
`HarrisNormOneCoefficientOrbitalDensity` asks that the vector of regular
orbital integrals, indexed by
$I=$ `Option {f : TestFunction σ χ // IsCentrallyCovariant D f}`, lie in the
closure of the span of the character vectors
$i\mapsto\int_{G_1}h_i\,\Theta\,d\mu$, where $h_{\mathrm{none}}=b$ and
$h_{\mathrm{some}\,f}$ is the restriction of $f$.

`Langlands.Analysis.mem_closure_span_of_forall_finsupp` reduces this to:
every finitely supported coefficient vector $a$ on $I$ that annihilates all
character vectors annihilates the orbital vector. `Finsupp.sum_option_index`
splits a sum over $I$ into the term at `none` and the sum over `some f`, with
the coefficient $a(\mathrm{none})$ and the finitely supported family
`a.some`. After this splitting, the annihilation of a character vector is the
hypothesis of `HarrisNormOneCoefficientOrbitalVanishingStatement` for
$t=a(\mathrm{none})$ and the family `a.some`, and the annihilation of the
orbital vector is its conclusion.
