# Separating terms in a sum of product characters

`Langlands.Character.productTraceMultiplicityOne` proves
`ProductTraceMultiplicityOneStatement`. The proof uses the fixed-vector
method of `ProportionalSeparation` with a finite family of additional
modules at each level.

## A weighted trace identity

Let `N` be a finite-dimensional simple module over a complex algebra and
let each `U i` be finite-dimensional and either simple or zero. Suppose
for every algebra element `r` that

\[
 \sum_i a_i\operatorname{tr}_{U_i}(r)=b\operatorname{tr}_N(r),
 \qquad a_i\in\mathbb N,\quad b\in\mathbb C,
\]

with convergence over finite subsets. Choose a nonzero `U j` with positive
weight. `weightedTrace` proves that `U j` is isomorphic to `N`.

At the unit the summands are natural numbers. They tend to zero along
the cofinite filter, so only finitely many can be nonzero. Suppose `N`
is inequivalent to `U j`. As in `ProportionalSeparation`, the projection
onto `U j` on the sum of two inequivalent simple modules commutes with
every module endomorphism by Schur's lemma. Jacobson density applied to
bases gives an algebra element realizing this projection (`separatePair`).
Multiplying such elements preserves the identity action on `U j` and kills
each of the other selected inequivalent modules (`killOthers`). Apply
this to `N` and the finite set detected at the unit. The resulting element
acts as the identity on all copies of `U j`. Thus the left side is a sum
of natural numbers with a positive term at `j`, whereas the right side is
zero. A finite partial sum containing `j` cannot have norm less than one,
contradicting convergence to zero.

## Application to distribution characters

`weightedCharacter` chooses a compact open subgroup fixing nonzero vectors
in the selected representation and the target. For every element of its
Hecke corner the distribution character is the trace on fixed vectors by
`CharacterSeparation.distribution_corner`. These spaces are finite-dimensional
by admissibility and simple when nonzero by irreducibility. The weighted
argument gives an isomorphism of corner modules. Corresponding nonzero
vectors have identical annihilators in the corner, so
`Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff` gives equivalence of the
original representations.

For a fixed index and place, test at every other place with a corner unit
on which the selected character is nonzero (`integralTest`). The resulting
weights are products of dimensions and the selected weight is positive.
Varying the test function at the remaining place now proves that every
factor at every index is equivalent to its target. Finally, choose a tuple
on which the target product has nonzero value `z`. Every summand equals `z`
by equivariance, and `tsum_const` gives `Nat.card ι • z = z`. Cancellation
forces cardinality one. This argument also handles the empty set of places.
