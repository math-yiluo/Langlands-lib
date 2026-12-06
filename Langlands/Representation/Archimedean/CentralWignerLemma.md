# Full-centre Wigner lemma for relative cochains

Let \(V,W\) be complex modules for a Harish-Chandra pair with a
finite-dimensional Lie algebra, with \(W\) finite-dimensional. Let \(z\) be
central in the enveloping algebra and fixed by the group adjoint action.
`subsingleton_tensorCohomology_of_ne_centralScalars` shows that if the actions
of \(z\) on \(V\) and \(W^\vee\) have distinct scalar values, every relative
cohomology group with coefficients in \(V\otimes W\) is zero.

The proof uses the equivariant PBW section to lift \(z\) to the tensor algebra.
Insertion in each word compares the left enveloping action on \(V\) with the
reverse ordered action on \(W\) given by the principal anti-automorphism.
The evaluation pairing identifies the latter scalar with the scalar on
\(W^\vee\). The lifted word gives an insertion tensor invariant under both the
Lie and group actions. Its evaluation is the difference of the two scalars,
so `subsingleton_cohomology_of_insertionEvaluation` applies.

`tr_mem_envelopingCenter` proves that the principal anti-automorphism
preserves the centre by applying it twice on the enveloping generators.
`contragredient_scalar_of_tr_scalar` transfers a scalar action to the
algebraic dual through the evaluation pairing.

The cohomological comparison is Wigner's lemma in Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition, I.5.3(ii). The proof here uses the relative
Chevalley–Eilenberg complex.
