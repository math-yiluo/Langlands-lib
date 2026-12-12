# Reduction of the essentially tempered correspondence

`KPTemperedCorrespondenceReductionStatement` isolates the implication used in the full-group case of Zou, *Local metaplectic correspondence and applications* (2023), Proposition 3.20. Its conclusion is `KPTemperedCorrespondenceStatement` with all choices of field, cover and central characters quantified there. It is conditional on six statements.

* `KPMetaplecticCorrespondenceStatement` supplies the essentially square-integrable correspondence of Theorem 3.6 on each block.
* `KPTemperedClassificationStatement` gives both construction and exhaustion by genuine tempered products (Proposition 3.17).
* `KPInducedProductLiftStatement` passes the character identity from factors to irreducible products (Propositions 3.4 and 3.10(1)).
* `KPCoverLiftUniquenessStatement` supplies uniqueness for the cover with fixed central character (Remark 3.2).
* `LocalFieldSquareIntegrableProductTemperedStatement` gives irreducibility and temperedness of the normalized linear product of square-integrable factors.
* `LocalFieldEssentiallyTemperedProductExponentStatement` gives a common real exponent for the factors of an irreducible essentially tempered linear product of essentially square-integrable representations.

The last two hypotheses express the linear classification facts used to pass between the metic product and its tempered normalization. In the direction starting from the cover, normalize the cover representation first and apply exhaustion. In the other direction, normalize the given linear factors by their common exponent. In either direction one can then compare products of square-integrable factors and restore the exponent by twisting. The degree of the cover multiplies the linear exponent relative to the cover exponent because the character identity uses the $n$th power map. This formulation separates the deduction from proofs of its six hypotheses.
