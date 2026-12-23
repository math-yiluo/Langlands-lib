# A meromorphic scalar test in the original Weyl models

This module derives a nonarchimedean analytic step in the maximal reduction of AGIKMS v3, §§2.1–2.3. It applies to the composite representative in `CompactModel.ContinuedStep`. The parameter varies along a translated exponential line in the unramified character torus of the intermediate Levi.

## Hypotheses

The source inducing representations, transported by the first representative, are identified with `lineTwist` by equivalences whose underlying linear equivalence is fixed. The three representatives belong to the chosen compact subgroup. The line contains at least one simultaneous regular value. A family of target functionals is assumed meromorphic on every flat target section over a set $U$.

## Transport and testing

`sourceMap` translates the source by the first representative and changes the inducing space. `sourceMap_flat` shows that a flat source has a single compact restriction after this operation. `targetMap` returns from the outer common-Levi target, including the Haar scale for the composite and the action of the central discrepancy. Unramified characters are trivial on the compact part of the intermediate Levi. Thus `LiftProduct.returnTarget_eq_on` applies to every parameter and zero. Since a fixed compact vector extends with its original values on the compact subgroup, `targetMap_flat` gives a flat section in the final Weyl model.

`total_apply` factors the continued total operator through these two maps and the actual outer common-Levi operator. `total_meromorphic` applies `PairOn.operator_meromorphic` to the transported source and the target functional composed with `targetMap`. The existence of one simultaneous regular value ensures that the factorization holds in every punctured germ. Consequently, if $J$ agrees with the continued total operator at simultaneous regular values, evaluating the target functional on $J$ of any flat source is meromorphic on $U$. This supplies the type of meromorphicity used in `Lift.LineEvaluations`. Continuity of the normalized operator at zero is a separate issue.
