# Exponential multiplication on smooth sections

`sectionExponential` multiplies the section of smooth germs on an open set
by $x\mapsto e^{\mu(1\otimes x)}$. The construction uses `sectionOfFunction`
and the evaluation map in `SmoothCartesianSection`. Opposite exponents
cancel by pointwise evaluation.

`exponentialSymbolShift` translates the generator $z$ of the symmetric
algebra to $z+\mu(z)$. Evaluation at $\nu$ after this substitution is
evaluation at $\nu+\mu$, by the universal property of the symmetric algebra.

`smul_sectionExponential` proves the operator identity
$p(D)(e^\mu v)=e^\mu p(D+\mu)v$. The real generator case follows from
`fderiv_sectionEvaluation` and the product rule. Tensor induction extends it
to the complexified directions and symmetric algebra induction to all
constant-coefficient operators. Applying this identity to powers of symbols
shows that the same exponent bound annihilating the section for the kernel
at $\nu$ also works for the shifted section at $\nu+\mu$.
