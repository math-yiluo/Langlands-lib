# Cartan expansion of the individual compact-picture entries

`OrbitCartanExpansion` states the existence of a single `OrbitCartan X` for
each `SourceSpace X` over a nonarchimedean local field of characteristic zero
with `AdmissibleCharacter X` and each compatible quotient measure `m`. Its
window is chosen before the rational Fourier data $s$, the semistandard datum
$t$, the realization `D : OrbitMatrixData X s t`, and both test functions.
For **every** such $s,t,D$ the statement asks for an `OrbitEntryExpansion`
of `D.matrix`. The realization determines the bases, slots, kernel and
spectral measure. The statement does not grant a free choice of a matrix
with easier entries. Existence of an appropriate realization and its
contraction against the two tests are separate assertions of
`OrbitMatrixRealization`.

The source for the method is J.-L. Waldspurger, *La formule des traces locale
tordue*, [arXiv:1205.1100v2](https://arxiv.org/abs/1205.1100v2), §1.7,
§§3.1–3.3 and §§3.23–3.24 (pp. 13–14, 48–50 and 92–93). This is an internal
entrywise formulation of the polynomial-exponential part of the argument.
In place of a uniform rapid estimate in a regular cone, the remainder here
only tends to zero along each translated ray. The formulation also requires
support and cutoff comparison on the fixed-center quotient separately for
each integrated entry.

Specifically, each $h,f,i,j$ must give an entry supported on finitely many
moving heights. On each full Cartan region its integral must exist and agree
with every finite cut containing those heights. For each level $k$ and each
lattice translation $x$, put $y=x+n(v,1)$. Subtracting the finite sum
$$ \sum_{\chi\in\operatorname{supp}p_k}\chi(y)\,p_k(\chi)(Y(y)) $$
from the compact window integral must give a quantity tending to zero as
$n\to\infty$. Both $p_k$ and its trivial-character constant $p_k(1)(0)$ are
available from the same expansion, by `p` and `constant`. The polynomial and
character conventions and the exact comparison are in `OrbitCapStability`.

There is no full-region estimate or finite-height hypothesis supplied as an
input to `OrbitCartanExpansion`. To use `OrbitCapStability` one must establish
both for the actual entries. No identification of the limit of $p_k(1)(0)$
as $k\to\infty$ is made in this statement.
