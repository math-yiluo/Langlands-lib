# Archimedean factors regular at one

AGIKMS, arXiv:2410.13504v3, Lemmas 2.2.1 and 2.2.2, pp. 39–41, use the values at one of the direct and dual $L$-factors of each adjoint grade. This module constructs `GradedFactor` for real and complex block presentations with purely imaginary radial exponents. The formulas use `LocalFactor.ArchimedeanPresentation`, `ArchimedeanGamma` and `ArchimedeanPairFactor`.

`ComplexBlocks` consists of complex character data. `RealBlocks` allows both real characters and inductions from complex characters. The radial exponents have real part zero in each case. Duality inverts the characters, including the inducing character in the real induced blocks. The proof that duality is involutive uses the double inverse on each block. Complex conjugation preserves the radial exponent and complex-to-real induction keeps the inducing exponent. The `pair` constructions use the block tensor formulas. In particular two real induced blocks give two induced summands, from the product and the product with the second character conjugated. Both exponents are the sum of the two original exponents.

For $\Re s>0$ the possible complex pole condition would require $s+u+|k|/2=-n$ with $\Re u=0$ and $n\geq 0$. Taking real parts rules this out. For the real character condition the same argument applies to $s+u+\delta=-2n$ with parity $\delta$. Thus `regular` holds for every such list, including the dual list. `factor` specializes to $s=1$. The two `grade` constructions pair these factors with the entire epsilon products at a supplied additive character scalar and positive measure scale.

This construction assumes the block presentation. It neither deduces the presentation from an inducing representation nor identifies its Artin gamma product with a local coefficient.
