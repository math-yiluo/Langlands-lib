# From elliptic to ordinary geometric coefficients

`OrdinaryPassageStatement` combines Proposition 10.3 and Corollary 10.4
of J. Arthur, *A stable trace formula I. General expansions*, §10,
pp. 137–141, with the geometric comparisons of §7, pp. 94–97. The two
conclusions separate the use of Global Theorem 1 for the ambient group
from the induction hypotheses.

## The family and its local data

Fix a solution of the ordinary recursion. `OrdinaryFamily.Inputs`
requires the invariant expansions on the indicated Hecke spaces,
normalization of the local tests, realized transfers, bounded preimages
and preservation of global parts. `Levels` supplies the invariant formula
(2.8), restriction and induction laws, discrete extended invariant
indices on bounded supports and coherent choices of the proper Levis
and of the enlarged elliptic settings. All use this solution, including
the central characters and the auxiliary extensions. Proper Levis have
smaller derived dimension. The auxiliary recursion also allows the
quasi-split inner form at equal derived dimension for a non-quasi-split
group.

For a fixed setting, `UnramifiedData` supplies the proper stable weights
$s^G_M$, quasi-splitness of the proper Levis when $G$ is quasi-split,
and discreteness of the extended endoscopic indices on bounded supports.
For each test at sufficiently large $S$ it requires `CoefficientInputs`
for the comparison of (10.12) with (10.13). These include the following
inputs.

* The constant terms and, for quasi-split $G$, the invariant expansion
  of the difference with the full elliptic term are given.
* `GapData.expansion` is the inductive expansion on proper auxiliary
  groups. `LeviLevelData.smaller` is the off-stable elliptic vanishing
  for quasi-split proper Levis on admissible indices.
* The auxiliary tests, weight descent, Levi correspondence, product
  transfer and unramified data, including the conditions on ramified
  images, are supplied as in `GapData`. The finite support, product
  coverage and admissibility conditions for the contributing terms and
  the projections to the indicated domains in `CoefficientInputs`
  are hypotheses.

The two exceptional sets are $V_{\rm ram}(G,\zeta)$ and $V_{\rm fund}(G)$
of Assumption 5.2 for the fundamental lemma, with the latter condition
as on p. 137. In the usual range take `extra` empty so that $V$ contains
their union. More generally each omitted exceptional place must belong
to `extra`. The hypotheses then require `CoefficientInputs` even when
such places are added in $S\setminus V$. A reduction of $V$ also needs
the family and level hypotheses for that setting. The statement gives
no automatic extension of a local identity to an exceptional place.

## Conclusions

`UnramifiedData.Formulas` gives (10.10) on $\Gamma^{\mathcal E}$ and,
for quasi-split $G$, (10.11) on $\Delta^{\mathcal E}$. The full terms
are the unit contributions (8.6) and (8.7). The proper terms use the
adjoint restrictions to $M$ and the ratios $|W_0^M|/|W_0^G|$. For
$\delta\in\Delta^{\mathcal E}\setminus\Delta$ the difference
$b^G(\delta)-b^G_{\rm ell}(\delta,S)$ vanishes. The formulas hold
eventually in the finite sets $S\supseteq V$, with a common bound for
all indices of any fixed stable semisimple part.

For the second conclusion `Products` requires restriction of semisimple
classes of products on $G$ and its proper Levis, and stability of the
first factor of a stable product on $G$. `GlobalOne` requires elliptic
Global Theorem 1 on admissible indices at all sufficiently large levels
for $G$ and each proper Levi. Then `GlobalOnePrime` gives
$$
a^{G,\mathcal E}(\gamma)=a^G(\gamma)
\quad(\gamma\in\Gamma^{\mathcal E}),\qquad
b^G(\delta)=0
\quad(G\text{ quasi-split},\ \delta\in\Delta^{\mathcal E}\setminus\Delta).
$$
The endoscopic orbital form agrees with both the invariant series and
the original invariant form. The quasi-split residual orbital form
annihilates stably null tests. `PartComparison` identifies the endoscopic
and invariant blocks on each stable semisimple part and gives stability
and off-stable coordinate vanishing there for the quasi-split residual
block. These conclusions concern the given choices of local data.
