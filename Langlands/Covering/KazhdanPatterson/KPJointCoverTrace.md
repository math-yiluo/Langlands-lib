# The genuine level trace of a global covering test

For a list of mixed exponents, `KPTraceCoverData.jointMomentScale` is the product of the inverse square roots of the local residue cardinalities raised to the respective nonnegative sum exponents. This is `tameScale` using the completions in the genuine trace. `jointMomentScale_ne_zero` follows by induction from positivity of the cardinalities. The determinant exponents enter through `tameLetters`, with adjoints for negative powers.

`genuineLevelTrace_word` writes the level trace as this scalar times the operator trace of the selected product and the outside action `jointTameOperator` in the order prescribed by `genuineLevelTrace`.

Suppose the selected set is nonempty with tame complement, the selected ordinary and covering Schwartz–Bruhat tests extended by units satisfy `kpJointFiniteData`, and the archimedean source is continuous and compactly supported with integrable joint transfer. Assume the full covering test after word insertion is continuous and compactly supported. Then `genuineLevelTrace_global` gives the level trace with this archimedean kernel as

$$
 s(l)\,\bigl(d\,\operatorname{Tr}(R(k_l)P)\bigr),
$$

where $s(l)$ is `jointMomentScale`, $d$ is `jointCoverNormalization`, $R(k_l)$ is `jointCoverOperator` for the test with `jointTameTest` inserted, and $P$ projects to genuine discrete input. The underlying invariant quotient measure is finite.

The proof obtains continuity and support before insertion from `kpJointFiniteUnits.full`, applies `jointCoverOperator_selected` and `jointTameOperator_word`, and extracts the scalar by `operatorTrace_smul_any`. This identity uses the chosen-basis trace and makes no assertion of trace class. In particular, the use of the trace here needs no cyclic permutation of operators.
