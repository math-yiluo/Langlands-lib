# Real places from unit-circle roots of a regular norm

Let $a$ be the twisted norm of a rational unit $δ$ and assume its reduced
characteristic polynomial is separable. The centralizer $L$ of $a$ is a
field. Its involution $c$ is the restriction of $x↦δσ(x)δ^{-1}$ and $L_0$
is its fixed field. `normCentralizerGenerator` is $a$ viewed in $L$.

## Real place criterion

`exists_regularNormFixedField_realPlace_of_root` takes an embedding $φ$ of
the CM field $F$ into $ℂ$ and a root $z$ of the reduced characteristic
polynomial mapped along $φ$, with $|z|=1$. It gives a real place of $L_0$
above the restriction to $E$ of the place defined by $φ$.

The proof uses `reducedCharpoly_eq_minpoly_of_separable` and invariance
of the minimal polynomial under the inclusion of the centralizer. Since
$ℂ$ is algebraically closed, the root gives an embedding $j:L→ℂ$ extending
$φ$ with $j(a)=z$. The identity `twistLinear_twistedNorm` gives $c(a)=a^{-1}$,
so $j(c(a))$ is the conjugate of $z$. The same intertwining holds on $F$
by `normCentralizerInvolution_onCM` and `embedding_cmConjugation`. By
`exists_sum_pow_of_commute_regular_division` every element of $L$ is an
$F$-linear combination of powers of $a$. Expanding the sum now gives
$j(c(x))=\overline{j(x)}$ on all of $L$. Thus the restriction of $j$ to
$L_0$ is real. Compatibility of the scalar maps gives the base place equality.

## Application to signature charts

`HasUnitCircleRoot` asks for one characteristic root of absolute value one.
In positive rank, ellipticity implies this by counting the roots over $ℂ$.
`exists_regularNormFixedField_realPlace_of_realFactorPoint` applies the
criterion to the signature chart by the reduced characteristic polynomial
comparison. With elliptic twisted orbital integral identities at that place,
its membership in the factorization set and a bi-invariant Haar measure,
`hasAlgebraChartTwistedData_of_unitCircleRoot` obtains the algebra chart
data for the sign argument.

## Origin

The criterion is derived from the regular division algebra and involution
identities above and the Mathlib extension theorem
`IntermediateField.exists_algHom_of_splits_of_aeval`. The application uses
`isRealFactorChart_signaturePlaceChart` and
`hasAlgebraChartTwistedData_of_realFactorChart`.
