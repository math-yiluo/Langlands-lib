# Analytic temperedness of normalized products from the weak criterion

`Langlands.AllFieldBZ.Classification.temperedProductReduction` proves
`TemperedProductReductionStatement`. Assume
`Langlands.AllFieldBZ.Classification.GLTemperedExponentCriterionStatement`,
the equivalence of analytic temperedness and weak Jacquet bounds for
admissible representations with unitary scalar action. Let $F$ be any
nonarchimedean local field with topological data, $n>0$, and $B$ a block
shape of $n$. Suppose that each complex representation $\sigma_i$ of
$\mathrm{GL}_{B_i}(F)$ is tempered modulo its center for every Haar measure
on the Borel central quotient. Then the normalized product is tempered
modulo the center of $\mathrm{GL}_n(F)$ for every such measure. The field
and vector spaces are in universe zero. Reducible factors are allowed.
The analytic criterion is a hypothesis of this implication.

For each factor `glBlockCentralQuotientTopology` supplies a Haar measure
on the central quotient. At that measure the analytic hypothesis gives
admissibility and a unitary central character. Pull this character back
along `scalarToCenter` to obtain $c_i$. The forward direction of the
criterion now gives `WeakJacquetBounds` for each factor. The bounds pass
to the normalized product by `weakJacquetBounds_normalizedProduct`.

The external tensor and its normalized induction are admissible. The scalar
calculation adapts the one in
`Langlands.Representation.Classification.SegmentConstituentCentralCharacterProof`.
The external tensor on constant block scalars acts by $\prod_i c_i$.
A right translation of an induced function by an ambient scalar equals
its left translation in the argument by the same scalar in the parabolic.
Covariance and triviality of the modulus there give the same character
on the induced representation. Its absolute value is one by the product
formula for norms. The reverse implication of the criterion therefore
gives analytic temperedness of the product.
