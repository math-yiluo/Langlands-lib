# Extending a comparison from the zero weights of split tori

`KottwitzKillingZeroWeightStatement` concerns two affine connected reductive
groups over the same field of characteristic zero, with Lie algebras of
equal dimension. Choose any homomorphism from a split torus into each
group. The tori may differ, and the maps need not be injective. Suppose
the **ambient** Killing self-pairings restricted to the two zero-weight
spaces have a `KottwitzHilbert.TraceDecomposition` of index $r$. The
statement asserts that the two full Killing self-pairings have such a
comparison with the same index.

This is an internal reduction for `KottwitzKillingDecompositionStatement`.
For example, one can seek a comparison on Lie algebras of Levi subgroups
that centralize split tori. The condition concerns the restrictions of the
original pairings, which can differ from the intrinsic Killing forms of
the centralizers.

The motivation is that `IsSplitTorus.exists_cocharacter_centralizer`
provides a single cocharacter retaining the whole centralizer. By
`Lie.mem_weightSpace_powerHom_iff`, its weights are the integral
eigenvalues for the bracket with its tangent vector. Invariance pairs
only opposite weights, and the Killing radical is central for a reductive
Lie algebra in characteristic zero. Thus the moving part should consist of
hyperbolic pairs. Equal dimensions on the ambient spaces and the zero
weights would give the same number of such pairs, contributing zero to
the comparison index. This module states the reduction.
