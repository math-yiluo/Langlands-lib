# Invariant forms on proper parabolic presentations

`inducedUnitarity` proves `InducedUnitarityStatement`. The reduction behind the statement is explained in [Unitarity of occurrences in a proper parabolic presentation](InducedUnitarity.md).

## The induced form

`ParabolicModel.Normalized.ind_unitary` starts with an invariant positive definite form $b$ on the Levi representation $\rho$. Van Dantzig's theorem supplies open subgroups arbitrarily close to the identity, and the closed subgroup $P$ is locally compact. Compactness of the quotient and unimodularity give `Induction.exists_compactQuotient_measure`. Its measure is positive on open neighborhoods of the identity and integrates locally constant functions of modular covariance invariantly under right translation.

For two induced vectors $f,j$, the function $x\mapsto b(f(x),j(x))$ is locally constant. At $qx$, left covariance applies $\rho(\operatorname{project}(q))$ and the scalar $a(q)$ in each argument. Invariance of $b$ cancels the Levi action, leaving the factor $\overline{a(q)}a(q)=\Delta_P(q)$. Thus the measure theorem applies. `Induction.integralInvariantPositiveForm_of_pos` gives the required positive definite form on the actual smooth induction.

## Tensor product and occurrence maps

`GeneralLinear.inductionPreservesForms` uses `FiniteTensor.invariantPositiveForm` on the GL representations. The residual support class has a preimage in the residual occurrence set, so the hypothesis supplies a form on its model. `InvariantPositiveForm.tensorProduct` gives a form for the external action of the product Levi. The preceding construction applies to this form.

For a proper presentation, each block dimension is a product of positive integers. The dimension sum is strictly positive because `Fin p.t` contains zero. `Presentation.smaller` now follows from the degree balance. `LocalSystem.unitaryMembers_below` substitutes the field equality of the residual key and extracts the unitarity conjunct from `Below` at this smaller index. The tensor result therefore applies to every residual support class.

Finally `Operators.unitaryMembers_of_ind` uses the compatibility part of the local intertwining relation. For any target occurrence, the inverse occurrence correspondence gives a residual occurrence together with a summand index. Preservation of labels identifies the target representation. The projection retracts the summand inclusion, hence the inclusion is injective. `IsUnitarizable.of_injective` pulls back the induced form along it. No identification of different occurrences carrying the same label is needed.
