# Primary composition factors from proportional integrated traces

`hasPrimaryCompositionFactors_of_proportionalTrace` concerns two admissible
Hilbert representations $\pi,\sigma$ with the zero group equal to the full group
and the Lie algebra of the split component zero. Suppose the Harish-Chandra
module of $\pi$ is irreducible. If the integrated operator traces of $\sigma$
are a fixed scalar $c$ times those of $\pi$ on **all** test functions for the
trivial split character, every simple subquotient of the Harish-Chandra module
of $\sigma$ is equivalent to the module of $\pi$. Simple subquotients here
are the quotients associated to covers in the stable submodule lattice.

## Proof

The argument combines `GKModule.hasPrimaryCompositionFactors_of_compressedTrace`
with the method of differentiating finite sums of coefficients from
`Langlands.Representation.Archimedean.GKOrbitTraceSeparation`.

Choose a left-finite weight on the maximal compact subgroup. Write $P,Q$ for
its finite-rank averages in $\pi,\sigma$. Apply the hypothesis to the left
average of each test function. By `integral_traceFunction` and
`integratedOperator_fullSliceLeftAverage`, the functions
$g\mapsto\operatorname{tr}(Q\sigma(g))$ and
$g\mapsto c\operatorname{tr}(P\pi(g))$ have the same test integrals.
Continuity and `eqOn_of_fullSlice_test_integrals` give equality everywhere.

`CompactCompression.orbitTrace` is a sum over an orthonormal basis of the
range of the average. It inserts a Harish-Chandra endomorphism between the
inclusion of the range and the group action. Inserting the identity recovers
the continuous trace function. Evaluation at the group identity gives the
algebraic compressed trace of the inserted endomorphism.

Right translation inserts a compact action on the left of the endomorphism.
Differentiation along $g\exp(tY)$ inserts the corresponding real Lie action
by `hasDerivAt_matrixCoeff_exp`. Complex linearity extends the identity to the
complexified Lie algebra. Induction on the free algebra therefore preserves
proportionality under insertion of any word polynomial, with the multiplication
step applying the right factor first.

For each vector of the second module, `CompactCompression.exists_average_eq_self`
supplies a weight whose average fixes it. The two averages for that weight are
word compressions by `CompactCompression.wordCompression`. Their proportional
compressed traces now give the conclusion by the algebraic criterion.
