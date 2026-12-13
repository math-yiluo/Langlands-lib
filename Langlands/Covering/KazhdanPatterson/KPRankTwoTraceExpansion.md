# Spherical moments before isolation for the rank-two cover

`KPRankTwoTraceExpansionStatement` states a trace formula input to
[comparison on matching tests](KPRankTwoMatchingComparison.md). It uses
the same hypotheses through the metic cuspidal realization $S$, the same
quantifiers over sufficiently large finite sets $V$, compatible local
models and linear components, and arbitrary covering Haar measures. The
degree is even and the twist zero. There are linear Haar measures and a
family $X_i$ of genuine discrete subspaces of the given quotient $L^2$
with irreducible admissible isotypic components $\pi_{iv}$ at $V$.
Outside lifts are required only under an eigenvalue condition below.

## Terms and multipliers

`KPRankTwoTraceExpansion` uses a set $J$ of extra indices alongside the
covering indices $I$, a distinguished finite place $w_0$ outside $V$
and numbers $0\le h_{kw}\le1$ for $k\in I\sqcup J$ and $w\notin V$.
These model the eigenvalues of spherical tests normalized to have value
one on $S$. The predicate requires the following implications.

* For $i\in I$, $h_{iw}=1$ implies `IsKPFinitePlaceGlobalLift` from
  $X_i$ to $S$ at $w$ in the given models.
* For $j\in J$, there is an isobaric datum $D_j$ distinct from the
  one-term datum of the positive-rank cuspidal class of $S$. There are
  spectral systems attached to that class and to $D_j$. Almost everywhere
  outside $V$ where the systems are defined, $h_{jw}=1$ implies equality
  of their Euler polynomials. This allows linear residual terms with
  several constituents in their support.

There is a continuous $\psi:\mathbb R\to\mathbb C$ with $\psi(0)\ne0$.
For each smooth real $g$ of compact support in $(0,\infty)$ there are
weights $a_i$ fixed before the choice of finite tests. Take anti-genuine
covering tests $\tilde f_v$ and linear tests $f_v$ satisfying the orbital
identity `KPHeckeIntegralIdentity` at every $x$ with $x^n$ regular
semisimple, using $x^*$ at twist zero. Write $q$ for the product of linear
traces of the supplied components and $p_i$ for the product of the traces
of $\pi_{iv}$. Set $c_i=a_i p_i$ and $b=q\int g(x)\psi(x)\,dx$.
There must be coefficients $c_j$ for $j\in J$ such that for every finite
set $T$ of outside places containing $w_0$ and every integer $k\ge0$,

$$
 \sum_{l\in I\sqcup J}\left(\prod_{w\in T}h_{lw}\right)^k c_l
 = b + \int_{\mathbb R} u(x)^k d(x)\,dm(x).
$$

`KPTracePowerMoments` requires `HasSum`. The measure $m$ on the real
line, almost everywhere strongly measurable $u$ with $0\le u<1$ almost
everywhere, and integrable complex function $d$ may depend on $T$ and
the tests but are fixed as $k$ varies. The zero remainder is allowed.

## Derivation and scope

The model is Y. Z. Flicker, *Automorphic forms on covering groups of
GL(2)*, Invent. Math. 57 (1980), §§4.0–4.3, pp. 163–171, especially
§4.1 (2), §4.2 (1)–(3) and §4.3 (1), and §5.3 (*) on p. 181.
Source `flicker-1980-covering-groups-gl2`, SHA-256
`ae4892286494572ea18a512b802c66f7d83af68c1e3dd603d7283e6e63a35d3b`.

The integral models the discrepancy of intertwining terms before
indirect comparison. For bounded spherical parameters separated from the
target by a coordinate $z$, a possible multiplier is
$1-|z-z_S|^2/B$ for $B$ larger than the maximum squared distance.
Products and powers correspond to independent places and convolution.
A varying continuous parameter taking the target value only on a null
set at $w_0$ would give the strict bound for the product. The function
$g$ models a profile on positive logarithmic eigenvalue ratios at one
infinite place, away from the singular orbit where §4.3 imposes vanishing.
The model for $\psi$ is a sum of the two Weyl translates of a spherical
inducing character, with other infinite factors absorbed into the scale.

These are motivations for the hypotheses. The predicate specifies only
numerical moments and their relation to lifts, traces and spectral systems.
A proof from the trace formula must construct suitable tests and measures,
justify the infinite-place profiles and orbital restriction (including
nonsplit real covers), identify the discrete and residual terms, compare
central and star conventions, and prove convergence and the asserted
local implications. This file does not prove that expansion.
