# Truncation of one ordinary Plancherel summand

`KernelSpectrum.PacketReduction` states an implication to
`TraceCriterion.TruncatedSpectralFormula` for arbitrary pairs of tests. It
separates the ordinary Plancherel resolution of the first test from the
analysis of a single orbit with a cutoff. Both inputs are propositions.
This module states the reduction and makes no assertion that either input
has been proved.

## Ordinary resolution

A `Projection` records a function of the test $h$ and a visibility predicate.
`IsPacket` requires a single choice of rational source Fourier data and one
literal semistandard index $t$ for all $h$. Convert $h$ to a rational
Schwartz function and take its Fourier section at $t$. Visibility means
that this section is nonzero. The value of the projection is the component
wave packet of this section multiplied by `GlobalSynthesis.sourceWeight`.
The condition includes membership in the component space. We use universe
zero for the ordinary source data. The twisted representations in the
conclusion have their own universe parameter.

`OrdinaryResolution` asks for a small family of such projections on each
source space over a characteristic zero nonarchimedean local field. For
each $h$ there must be a finite set containing every visible index and
recovering $h$ pointwise by summation. This is modeled on the literal
summation in Waldspurger, *La formule de Plancherel pour les groupes
$p$-adiques*, VIII.1 (1)–(2), p. 320, before grouping by association.
The small index type and visibility formulation are internal ways to
transport that finite support to the two-test kernel.

## Single orbit input

`packetKernel` replaces $\overline{h(y)}$ in `ellipticKernel` by
$\overline{(P h)(y)}$, retaining the weighted conjugation of $f$.
`PacketEstimate` requires one subgroup of the fixed centre with compact
quotient, orbit measure, parameter group, direction and cutoff system for
all such packets on the given space with admissible character. Along each
translated ray the cutoffs are eventually one over the preimage of each
compact set modulo the fixed centre. For each packet the inner integral
and the outer integral with cutoff must be integrable in their respective
variables for all $h,f$.

`LatticeExpansion` prescribes a scalar asymptotic for the resulting
integral $J_k$. On each mesh $k$, subtract

$$
 p(Yy)+\sum_i \chi_i(y)Q_i(Yy),\qquad y=x+m v.
$$

The remainder must tend to zero as $m$ tends to infinity for each $x$.
Here $Y$ is additive with finitely many complex coordinates, the
polynomials are multivariate, and the finitely many additive characters
are nontrivial. The values $p(0)$ must converge as $k$ tends to infinity.
The parameter group is only required to be abelian. No uniform error in
$x$ or $k$ is required. This version of the hypothesis gives actual
polynomials and frequencies from which one can derive the annihilating
differences of `HasSpectralLimit`.

The limiting scalar is a finite sum of integrals over `Fiber` families
fixed before either test is chosen. Each family has a compact Hausdorff
parameter space with a finite Borel measure, a source Levi with admissible
character, a family of tempered representations with intertwiner and a
pairing continuous in the parameter for each test pair. The pairing must
vanish pointwise when $h$ is invisible. At each parameter it must be a
finite sum $\sum_j \overline{a_j(h)}b_j(f)$ of tensors of distributions.
In each tensor, either $b_j$ is the specified trace after taking the
constant term, or $a_j$ factors through a proper source Levi constant
term. This is designed to give one weight independent of $f$ in `Block`
by collecting all tensors of the first kind. Only the total pairing has
a continuity requirement. The tensor decompositions can vary pointwise.

## Relation to the twisted formula

The motivation is Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, §§1.7, 3.1–3.2, 3.24–3.26 and 5.4(ii). The lattice
condition models extraction of the zero frequency and refinement of the
mesh. The finite spectral families model the terms in the calculation
before regrouping, and the alternatives for the two factors encode the
part of descent needed for `Block.split`.

`PacketEstimate` is an internal analytic hypothesis. In particular the
ordinary resolution here acts in the conjugated slot, whereas the source
calculation resolves the other test. Relating the two requires tracking
conjugation, inversion of the conjugating variable, the cutoff and measure
normalizations. The formulation also asks for integrability and pointwise
vanishing on invisible sections separately for each literal packet.
The references motivate these requirements and do not by themselves
supply that realization in the indicated types.
