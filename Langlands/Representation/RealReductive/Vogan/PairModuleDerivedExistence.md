# Derived right adjoint values for small Harish-Chandra pairs

`derivedRightAdjointExistence` proves `DerivedRightAdjointExistence` for every geometric map of pairs whose group and Lie algebra are in `Type`. For a small module of the source pair and a natural number $n$, there is a small module of the target pair realizing the $n$th derived right adjoint to restriction in the sense of `IsDerivedRightAdjointValue`. This construction allows zero cohomology.

The proof unpacks the resolution model in `CohomologicalInduction` using the two existence theorems of `PairModuleAdjointExistence`.

* `resolutionExistence` begins with $A_0=D$. Embed $A_n$ into an injective $I_n$ by $j_n$ and take the quotient map $p_n$ onto $A_{n+1}$. The image of $j_n$ is stable under both actions, so the quotient is again a pair module. The differential $j_{n+1}p_n$ has kernel $j_n(A_n)$ by injectivity, and image $j_{n+1}(A_{n+1})$ by surjectivity. This gives exactness and the complex identity.
* `rightAdjointComplex_exists` takes the right adjoint term by term. Compose evaluation with the original differential and lift by adjunction. The composite of two successive lifts and zero have the same evaluation, so uniqueness gives the complex identity again.
* `cohomology_exists` takes the kernel module and quotients by the inverse image of the boundaries under the inclusion. Both actions preserve this subspace by equivariance of the preceding differential, with zero boundaries in degree zero.
