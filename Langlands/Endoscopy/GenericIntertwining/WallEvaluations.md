# Two scalar evaluations on a classical wall

`LeviParabolic.UnitEvaluation` fixes a vector at zero with functional value one and assumes multiplicity one there. It also records analyticity of the functional at zero on flat families. Given a regular action in a flat picture, `specialize` deduces equivariance at zero from equivariance on an accumulating set. `relation` uses `SingleFlatTest` to extend a scalar identity for the flat extension of this vector to a coefficient relation on all flat sections. The induction at zero can be reducible.

For two chambers $Q,R$, use such vectors at both ends, a forward `WallWord` and a `DualWord` for the return. `WallEvaluations` asks for two scalar comparisons, each at parameters accumulating at its own point. In the forward comparison apply the shifted operator to the extension of the $Q$ vector translated by the central shift. In the return comparison apply the inverse-lift operator to the extension of the $R$ vector translated to the Weyl target. The multipliers are the ordered products of the respective step coefficients.

## Proof

`forward_scalar` intersects the accumulating comparison with the germ in `WallWord.product`. The shifted target is the original target on the common-Levi entry. The source gains the central pinning factor, which also appears in `conjugateGamma_eq`. Cancelling this unit gives the prescribed `wallScale` times the original-character gamma product. `backward_scalar` uses `DualWord.product`, the opposite weight bijection and duality of the pair representations. The result has inverse scale and the opposite-character gamma product. Neither direction divides by a gamma value.

`WallEvaluations.tests` applies `relation` separately on two preconnected neighborhoods of zero. It yields `GammaTests` from these computations, meromorphic entries, regular flat pictures, analytic tests, simultaneous equivariance accumulating at zero and the indicated generic irreducibility and admissibility. The last conditions are needed for the subsequent scalar composition argument. The two scalar computations and the word data remain inputs.

## Origin and conventions

This criterion is derived for the maximal reduction in AGIKMS v3 (arXiv:2410.13504), Theorem 1.8.1 and §§2.1–2.3. The same-Levi convention is that of Appendix A.6. The products use the revised §2.6 (S1′) choice, with the opposite character in both the inverse Weyl constant and the gamma factors. The field comparison in `WallWord` and `DualWord` depends on that choice. In (S2′) the inverse Weyl constant uses the original character, so the forward central cancellation would require a separate field sign calculation. No general proof of the rank-one coefficient formula is asserted here.
