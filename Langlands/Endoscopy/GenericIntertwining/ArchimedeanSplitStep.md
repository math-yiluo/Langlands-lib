# The smooth split step over the real and complex fields

AGIKMS v3, §2.6, pp. 52–53, reduces a principal series calculation to simple reflections. The split integral, lift and direction of the coefficient equation here follow §2.7, Proposition 2.7.3, pp. 58–59. The following gives a conditional transfer of the archimedean scalar calculation to a smooth induced representation and through an outer parabolic induction.

`SplitFormula` asserts `Split.ContinuedComparison` on continuous scalar sections obeying the specified upper triangular law. With $u=s+v$ for character exponent $v$, the two theorems supply this input for the local factor `gammaValue` and the scaled character of parameter $a$.

| Theorem | Field | Exponent multiplier | Positive scale $c$ | Strip |
| --- | --- | --- | --- | --- |
| `SplitFormula.real` | $\mathbb R$ | $1$ | $c^2=\lvert a\rvert$ | $0<\Re u<1$ |
| `SplitFormula.complex` | $\mathbb C$ | $2$ | $c=\|a\|$ | $0<\Re u<1/2$ |

`SplitStep` fixes a continuous homomorphism from $\mathrm{SL}_2(F)$, Weyl lift and measure, scalar coordinate $\ell$ on the inducing representation, and two Jacquet cell charts for the same measure and character. The source functional $\Lambda$ must be given by an absolutely convergent integral. On the target there must be a Jacquet continuation on an affine line through the reflected parameter. Its height in the chart is $\log(1+\|x\|^2)$, its region of integral agreement meets the open right half-plane and its value at zero on flat transports gives $\Lambda'$.

Suppose $J$ realizes the given Weyl integral and $\ell$ has the specified `SplitWeight`. Then `SplitStep.coefficient` proves
$$
\gamma\,\Lambda'(J f)=\Lambda(f).
$$
Continuity and upper triangular covariance allow the scalar calculation on `splitRead` of $f$. The target continuation restricts along its cell chart by `SplitCell.continuation`. By `SplitRoot.intertwine`, the function on this chart comes from the scalar intertwiner. This allows `ContinuedComparison.coefficient` to identify the product with the ordinary scalar source integral, which `SplitCell.pull` evaluates as $\Lambda(f)$.

`WeylLift.reduction_of_split` applies `reduction_of_heredity` to this equality. Its two heredity data must use these inner functionals and the same outer cell. It requires compatibility of quotient measures and realizations of the inner and ambient operators. The label $i$ must have scalar $C(i)=\gamma$. It produces the ambient `Reduction` for the one-letter list $[i]$. Constructing the charts, continuations and section bounds, or converting the label to the normalization for a different pinning, requires additional input.
