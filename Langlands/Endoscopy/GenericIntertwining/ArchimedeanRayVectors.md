# Recognizing the weight basis on a crossed ray

For the quotient measure in the split archimedean reduction of AGIKMS v3, §1.7 and Theorem 1.8.1, we need to recognize the basis in coordinates chosen independently of the intertwining integral. `RootBases.rayBasisExp B V` collects the exponentials of the fixed weight basis vectors **lying in** the real subspace `V`. Membership of the vector in `V` is tested before taking the exponential.

`rayBasisExp_inversion` computes this set for the target inversion space transported back by the inverse target label. By `mem_inversionBasis`, a transported vector belongs to the inversion basis exactly when it comes from the fixed basis. The two adjoint maps are inverse, and equivariance of the exponential gives the equality of the group elements. This argument does not require global injectivity of the exponential.

At a crossing of a positive direction $\alpha$, `WeylLift.raySpace_cross_neg` identifies this subspace with the sum of weight spaces on the negative ray. Apply `raySpace_cross` with the two labels interchanged, since the new positive direction is $-\alpha$.

For a split radical inside a refinement, `SplitRadical.rayBasisExp_eq` now identifies the set exactly with the image of `basisParam` under the upper unipotent map of `targetChart`. This follows from `exp_basisParam` and surjectivity of the reindexing equivalence. In particular, an exhibited member really occurs in the basis used for the integral.
