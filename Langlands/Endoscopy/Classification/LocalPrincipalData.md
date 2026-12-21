# Parabolic data at a principal comparison

Xu, *On Mœglin's parametrization of Arthur packets for p-adic quasisplit
Sp(N) and SO(N)*, Appendix A, pp. 946–950, (A.1)–(A.3) and the discussion
after Proposition A.4, compares the Jacquet modules for a fixed twisted
parabolic with those for several ordinary parabolics. `GLComparison.PrincipalData`
combines [the cut labels](LocalPrincipalSigns.md) with
[the parabolic terms](LocalPrincipalTerms.md) for this comparison.

## Data and normalization

For each stable cut $s$, `cut` specifies the diagonal Levi of the GL chart,
its twist and the normalized constant term. `ordinary` and `descent` give
the ordinary parabolic and constant term at a classical label $q$.
The labels are total indices for convenience. The alternating sum uses
only `standard`, and the comparison at $s$ uses only the labels
$q_b=\operatorname{project}(s,b)$ with $b\in\operatorname{weyl}(s)$.
There is a separate set `levis` of orbital rows for each such $b$, even
when two choices give the same $q_b$.

`Presents` identifies the packet matching relation on connected tests with
all the ambient equations from `rows`. `Normalized` expresses the value of
the classical dual at the neutral component on each irreducible as the
alternating sum of the induced Jacquet characters on the open subgroup.
No individual term is required to be the restriction of a full-group
virtual character. In particular this permits individual parabolics
exchanged by an outer automorphism.

A geometric application must identify the labels and rows with the
standard parabolics, relevant embeddings and actual transfer data. The
structure alone does not impose these identifications, trace formulas or
transfer laws.

## Compatibility predicates

Write $C_s$ for the unsigned trace `cutTerm` in the target chart and
$J_s$ for the twisted Jacquet distribution. For a finite virtual character
$v$, let $I_q(v)$ and $J_q(v)$ be `termSum` and `jacSum`. Both are linear
extensions of characters of actual representations. Then `Jacquet` says
that whenever the input trace transfers from $v$ on all matching pairs,

$$
 J_s(\phi)=\sum_{b\in\operatorname{weyl}(s)} J_{q_b}(v)(\psi_b)
$$

for all Levi tests satisfying the specified orbital equations for each
embedding. The tests $\psi_b$ can vary independently subject to those
equations. In the empty case the right hand side is zero.

`Induction` takes this last identity at a fixed cut and a fixed $v$ as its
hypothesis and concludes, on every matching ambient pair $(f,t)$,

$$
 C_s(f)=\sum_{b\in\operatorname{weyl}(s)} I_{q_b}(v)(t|_{G^\circ}).
$$

`MatchesConstants` states the descent of all ambient row equalities to
Levi row equalities on the normalized constant terms. `OrdinaryTrace` and
`CutTrace` are the two induction character formulas on the corresponding
Jacquet modules. These are separate predicates so that the spectral and
geometric ingredients can be identified individually.
