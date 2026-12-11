# Growth and extension of the monodromy amplitude

The exponential growth bound for the period factors used in Appendix A.1 of
Casselman and Miličić, *Asymptotic behavior of matrix coefficients of
admissible representations*, Duke Mathematical Journal 49 (1982),
869–930, follows directly from their expressions on a monodromy block.

Lean bounds a degree-\(n\) binomial polynomial at \(s\) by a constant times
\(\exp(n|s|)\). It expands the descending Pochhammer polynomial and uses
\(|s|\le \exp(|s|)\) termwise. The norm of the scalar power of \(\chi\)
is at most \(\exp(|\log\chi||s|)\). Adding the bounds for the finite
binomial series gives `exists_norm_monodromyBlockPower_le`.
Submultiplicativity of the norm then gives
`exists_norm_monodromyTuplePower_le` on the full finite coordinate space.

On the strip \(|\operatorname{Im}w_i|\le\pi\), the norm of the tuple
parameter is bounded by a constant times \(1+\sum_i|\operatorname{Re}w_i|\).
`HasLogarithmicExponentialGrowth` states that a function has at most
exponential growth in this sum, uniformly on the strip. If evaluation
satisfies this bound, so does its composition with the opposite powers.
`exists_norm_logarithmicMonodromyAmplitude_le` bounds the factor contributed
by the opposite powers independently of the size of the evaluation.
Periodic descent and the monomial extension theorem now give
`exists_holomorphic_logarithmicMonodromyAmplitude`. Its identity
recovers the monomial multiple of the original evaluation by composing
the extended amplitude with the positive powers on the logarithmic
domain.
