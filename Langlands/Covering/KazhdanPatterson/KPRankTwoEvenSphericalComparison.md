# Spherical trace comparison in even degree

`KPRankTwoEvenSphericalComparisonStatement` states a weighted comparison for
rank two and twist zero. `kpRankTwoLiftedTraceIdentity_of_spherical` proves
that this comparison and the [general cuspidal trace identity](KPCuspidalLiftedTraceIdentityStatement.md)
together imply the [rank-two trace identity](KPRankTwoLiftedTraceIdentityStatement.md).
Both comparisons are hypotheses of the deduction.

## Global assertion

Take the number field, cover, local topologies, measures and metic cuspidal
realization of the rank-two trace identity, with $n$ even. There is a finite
set $V_0$ of finite places such that the following holds for **every** finite
$V$ containing $V_0$. Supply local linear components and character lifts
$\widetilde\tau_v$ for $v\in V$ compatible with the adelic factor topologies,
and Haar measures as in the rank-two trace identity. There is a family of
genuine discrete subspaces $X_i$ lifting at every finite place outside $V$.
At each $v\in V$ the subspace $X_i$ is isotypic for an irreducible admissible
representation $\pi_{iv}$. For tuples $f$ of Schwartz–Bruhat functions write

$$
p_f(i)=\prod_{v\in V}\Theta_{\pi_{iv}}(f_v),\qquad
q_f=\prod_{v\in V}\Theta_{\widetilde\tau_v}(f_v).
$$

The required relation is `KPWeightedSphericalComparison` with these $p,q$.
The variables $W$ consist of one slot for each finite place outside $V$ and
one extra slot, allowing joint tests at infinity.

## Signed comparison and separation

There are complex algebras $R_w$ and systems of algebra characters
$\chi_{jw}$ indexed by $j\in J$. For each element of $R_w$ the character
values are uniformly bounded in $j$, and their conjugates are realized by a
single element of $R_w$. Coefficients $c_f(j)$ give the unconditional equality

$$
\sum_{j\in J} c_f(j)\prod_{w\in T}\chi_{jw}(h_w)=0
$$

for every $f$, every finite $T\subset W$ and every family $h_w\in R_w$.
On the joint eigensystem of a distinguished index $j_0$, the indices are
bijectively parametrized by `Option ι`. The term `none` is $j_0$ with
coefficient $-a q_f$. The terms `some i` have coefficients $a p_f(i)$,
with the same nonzero $a$ for all $f,i$. The other systems have unrestricted
coefficients subject to the summation condition.

`KPWeightedSphericalComparison.hasSum` uses the empty product to see that
$c_f$ is summable. [Bounded character separation](../../TraceFormula/BoundedCharacterSeparationStatement.md)
then gives sum zero on the designated system alone. Reindex by `Option ι`,
add $a q_f$ at `none`, restrict to `some` since the omitted value is now
zero, and multiply by $a^{-1}$. This gives $\sum_i p_f(i)=q_f$ with `HasSum`.
The even-degree deduction takes $V=V_0$. In odd degree the only index in
`KPMezoAssumptionOne` is $2$, coprime to $n$, and the second gcd is with
$2(1+2\cdot 0)-1=1$. The general identity then suffices at its initial set,
without using exhaustion.

## Origin and scope

The model is Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*,
Invent. Math. 57 (1980), §4.3, pp. 170–171, including the separation in the
proof of (1), and §5.3, p. 181, display (*). The formulation retains the
spherical tests before separating the unramified data. It moves the linear
term to the left and allows a common factor from tests at infinity. The
algebra conditions are precisely those needed for bounded character
separation. No particular Hecke algebras or archimedean transforms are
prescribed, and the family need not exhaust the discrete spectrum.

This is a derived input. Obtaining it from a trace formula requires matching
the given local lifts, identifying the selected terms outside $V$, handling
central characters and proving convergence. In particular the archimedean
orbital condition in §4.3 requires justification of a common nonzero factor
on the selected terms. The formulation does not assert that every test at
infinity works or that a real covering group splits.
