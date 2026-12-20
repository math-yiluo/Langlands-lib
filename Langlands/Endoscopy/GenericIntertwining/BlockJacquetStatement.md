# Existence of the GL Jacquet family

`BlockModels.JacquetExistence` states the analytic input to the generic
comparison on standard block induction over a nonarchimedean `PadicField`.
It specializes the holomorphic Jacquet integral in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.8, p. 27, to the parameter lines used to compare local coefficients
in §2.1, pp. 36–38. This file states the proposition without proving it.

The hypotheses are irreducibility and temperedness of each block, and a
nonzero linear form on their tensor product transforming by the product
of the upper unipotent characters of the blocks. The parameter zero in the
Levi character condition suffices because determinant twists are trivial
on these unipotent groups. The additive character is continuous, unitary
and nontrivial. The scalar entry measure can be any additive Haar measure.
The self-dual measure is the choice used in the normalized comparison.

The conclusion gives a single `JacquetFamily` on the full parameter space.
It has nonzero values as linear forms at every parameter and entire scalar
evaluations on flat sections along every affine line. For each line with
strictly decreasing real slopes, it requires absolute convergence with the
prescribed value in an open set containing the positive real tail. This
formulation gives overlapping regions for comparison in stages. It also
includes the compact model and flat lifts of `JacquetCell.Continues`.
