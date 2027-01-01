# Summing matrix entries on a single ordinary orbit

`orbitMatrixReduction` proves `OrbitMatrixReduction`. Its hypothesis is
`OrbitMatrixAsymptotics` at the same representation universe. In particular,
the existence of the entrywise expansions, the identification of their
constants and the one-slot trace and face comparisons are analytic inputs.

## Truncation and integration

Take the entire fixed center $Z$ as the subgroup of truncation. The center
is closed and the equation fixing the origin in the twisted space is a
closed condition. The ambient group is unimodular by rational reductive
unimodularity, and the center subgroup is commutative. As in
`KernelExpansionReduction` this gives a compatible quotient measure by
`compatibleMeasureExists`. The intermediate quotient is a singleton.

Use the indicator of each compact region supplied by the matrix hypothesis.
The left projection for $Z\leq Z$ is the identity and inversion takes a
compact set to a compact set, proving exhaustion. The pushed-forward
measure is finite on compact sets because their inverse images under
quotient inversion are compact. Every integrated entry is continuous,
so it is integrable on the region. The inner integral is a finite sum of
these entries. `integrate_entries` proves integrability of its product
with the indicator and expresses the integral as the sum of the region
integrals, keeping the pushed-forward measure throughout.

## Contracting chamber families

At a fixed parameter, evaluate each coefficient of the finitely supported
vector $A(h)$ there and multiply it by the corresponding scalar $c_i(P,z)$.
Summing gives a linear form on tests. The rules for addition and scaling of
finitely supported sums account for any change of support. Do the same for
$B(f)$ and $d_j(P,z)$. Finite linear combinations preserve smoothness and
wall agreement, including for the conjugate of the second family. The trace
identity is the given contraction at zero. The face sum `cQM` commutes with
the first finite contraction. Its prescribed limit is zero when the
proper Levi constant test is zero. A vanishing Fourier component makes
$A(h)$ zero, so its support is empty at every chamber and parameter.

For each entrywise product, `smoothExtension` gives a limit of `cM` at the
origin through the regular set. Density makes the filter nontrivial and
identifies that limit with `familyZeroValue`. Expanding the two sums inside
`cM`, commuting finite sums and passing to their limits gives

$$
 (c(h)\overline{d(f)})_M(0)=
 \sum_{i,j} A_i(h,w)\overline{B_j(f,w)}(c_i\overline{d_j})_M(0).
$$

This evaluates the product without a splitting formula. The supports on
the right are independent of the spectral parameter. The individual pairs
are continuous, so the left side is continuous as well. Their integrals
on the compact parameter space with finite measure commute with both
sums. `sum_constants` also commutes the finite sum over spectral terms.

## Lattice expansion

The common coordinates allow addition of the finitely supported polynomial
coefficients, even when frequencies cancel. Evaluation of the coefficient
of the trivial character at zero is additive. At each level and offset the
error of the sum is the sum of the errors. Induction over the supports
therefore adds the expansions and their limiting constants. Finally
`to_lattice` removes the trivial character from each support and enumerates
the remainder by a finite ordinal. If the trivial character was absent, its
coefficient is zero. This gives `LatticeExpansion` with the integrated
unsplit products as limiting constant.
