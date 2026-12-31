# Insertion of one auxiliary finite place

This gives a version of the enlargement in Arthur, *A stable trace
formula III. Proof of the main theorems*, §5, proof of Corollary 5.2,
pp. 71–73, in the discrete system of a global K-group. It separates the
choice of the new place from the local spectral hypotheses there.

`TensorLevels.insert_level` produces a finite threshold containing the
exceptional and original places. For every finite $V$ past that threshold
and every finite place $p$ outside $V$, an `AuxiliaryLevel` refines the
initial level $L$ with set of places exactly $V\cup\{p\}$. The proof
applies `eventually_compatible` and `eventually_discreteLevel` together.
The former uses one compatible level obtained from cofinality. This
argument permits extra places in $V$ beyond those of $L$.

`AuxiliaryLevel.Factors` designates $p$ as the auxiliary place of a
source product and identifies its finite factors with the corresponding
local components. Away from $p$ the whole spectrum is allowed. At $p$
the excluded rows must belong to the kernel for the transported compact
open subgroup. `Factors.covers` applies `TensorMaps.ofComponents_covers`.
The uniqueness of the finite component at the old places is supplied
by `GlobalKGroup.finite_index_subsingleton`.

`TensorLevels.single_coverage` first increases the exceptional set to
the insertion threshold and applies `TensorLevels.coverage` to the finite
family of tests. It then selects $p$ outside the resulting $V$ from any
prescribed infinite set. The enlarged tests belong to the product span
for every choice of `Factors` at this level. The theorem constructs the
level and proves this implication without asserting existence of the
local spectral data in `Factors`.
