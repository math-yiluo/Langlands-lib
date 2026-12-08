# Regular values of ordinary and completed-normalized block swaps

`completedNormalizedBlockSwapValue` takes a scalar ordinary evaluation
\(M\), a completed pair function \(\Lambda\) and its epsilon factor \(E\).
It is the meromorphic normal form of the pointwise quotient of \(M\)
by `rankOneNormalizingScalar Λ E`.

`blockSwap_normalForms_at_regularScalar` assumes \(M\) is meromorphic,
that the completed scalar is holomorphic and nonzero at \(z\), and
that the quotient has the punctured germ of a function \(N\) holomorphic
at \(z\). The completed-normalized value is then holomorphic at \(z\)
and equals \(N(z)\). The normal form of \(M\) is holomorphic there
and equals the completed scalar at \(z\) times \(N(z)\).

The proof uses the agreement of meromorphic normal forms when the
punctured germs agree. For the ordinary evaluation, the scalar
remains nonzero near \(z\), so multiplying the punctured quotient
identity gives agreement with the holomorphic product.

`blockSwap_normalForms_at_equal_self_pair` specializes this result
to \(z=0\) under the hypotheses of `rankOneNormalizingScalar_at_zero`.
These include the simple self-pair poles, the holomorphic unit
epsilon factor and the reflected functional equation. Its value
\(-1\) for the completed scalar gives \(-N(0)\) for the ordinary
normal form. This is the scalar comparison used at equal parameters
in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
ÉNS 22 (1989), §II.1, p. 644 and §III.2, pp. 654–655
(`moeglin-waldspurger-1989-residual-spectrum`). The equality of
the normalized germ with the holomorphic evaluation is a premise.
