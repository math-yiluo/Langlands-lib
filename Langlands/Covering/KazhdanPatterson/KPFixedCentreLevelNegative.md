# Negative contributions at small levels

Suppose `HasKPPairedTrace` holds, with first target $\chi_j$. Assume
`HasKPIntegralSpan` at the first place. At the other place each nonzero
$\psi_k$ must be the distribution character of an irreducible admissible
representation, with common Haar measure $\nu$.

`HasKPPairedTrace.level_bounds` deduces `HasKPLevelBounds`. There is an
integral probe $x$ at the first place and there is some $k\in W$ with
$\psi_k\ne 0$. For each finite list $l\subseteq W$ with $\psi_k\ne 0$ on
$l$, take any sufficiently small open subgroup $V$ at the opposite place.
It is compact. Let $d_k$ be the value of $\psi_k$ at the identity of the
Hecke corner of $V$. Then $d_k$ is a nonnegative integer for every $k$ and
positive on $l$. For **every** integral probe $x$ the set
$S=\{k\in D:x_k<0,\ d_k>0\}$ is finite and

$$
x_j \sum_{k\in l}d_k \le \sum_{k\in S}(-x_k)d_k.
$$

Here $W$ indexes the single sum at the opposite place and $D$ the double
sum. The subgroup threshold depends on $l$ and works for all probes.
`HasKPLevelBounds.negative` applies the estimate to a singleton with
nonzero character. It shows that for every probe there is a negative
entry on $D$ with nonzero opposite character.

## Derivation

The two restricted single sums detect nonzero distributions. Integral
span gives a probe, and nonvanishing of the second sum forces a nonzero
term. At the corner identity the character is the dimension of the space
of $V$-fixed vectors, by `Character.distribution_cornerTestFunction`.
For zero distributions take dimension zero. For each member of $l$, fix a
nonzero vector and a compact open subgroup fixing it. Intersect these
subgroups with a compact open subgroup to obtain a threshold, including
when $l$ is empty. All smaller open subgroups still fix these vectors.
The estimate now follows from `HasKPMixedCancellation.negative_bound`,
which permits this choice of test at the second place.
