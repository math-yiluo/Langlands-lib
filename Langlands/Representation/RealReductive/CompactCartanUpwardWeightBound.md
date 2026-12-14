# Weight bounds for translation toward a more dominant parameter

`IsCyclicFullHighestWeightVector` means that a nonzero vector of a specified
compact Cartan weight is killed by all positive root spaces and generates
the module for the full complexified Lie algebra. The results here give the
weight comparison needed to isolate an upward translation by the Casimir.
They are derived from the cyclic weight description and the reflection
argument of `CompactCartanFullFiniteHighestWeight`.

For a highest weight $μ$, applying `CyclicCompactCartanWeights` in the
opposite chamber gives the highest line and expresses each weight $η$ as
$μ$ plus a sum of negative roots. Thus $η$ is imaginary if $μ$ is imaginary,
and its imaginary part on every element of the closed positive chamber is
bounded above by that of $μ$.

In finite dimension, the powers of any nonzero-root operator must eventually
kill a generating weight vector. Otherwise evaluation on a Cartan element
where the root is nonzero gives infinitely many distinct eigenvalues of one
operator. Nilpotence of the adjoint operator then gives local nilpotence on
the entire cyclic module.

For an inner-type group and imaginary $μ$, the simple-root triples can
therefore reflect $η$ into a dominant occurring weight $τ$ of equal squared
norm. For the compact Cartan pairing $q$, the chamber bound evaluated on
the coroot vector of $τ$ gives $q(τ,τ) ≤ q(μ,τ)$. Nonnegativity on $μ-τ$
now gives $q(η,η) ≤ q(μ,μ)$.

If the positive system is defined by a form $λ$ and $η ≠ μ$, the negative
root sum is nonempty. Hence $q(λ,η) < q(λ,μ)$. Expanding both squares shows
that $λ+η$ has strictly smaller squared norm than $λ+μ$. For imaginary $λ$
the trace Casimir formula in `CompactCartanCasimirEigenspace` then proves
that the two central characters are distinct.
