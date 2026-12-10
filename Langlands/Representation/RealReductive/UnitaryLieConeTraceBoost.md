# Cone trace in matrix entries

Let \(J=\operatorname{diag}(s_a)\) in one factor, where \(s_a=1\) if
\(a<p_i\) and \(s_a=-1\) otherwise. Write \(u\) for the matrix of the
group element in this factor and \(D(\theta)=\operatorname{diag}(\mathrm{i}\theta_a)\).

`unitaryLieConeTrace_conj_torusAngleMap` expresses the cone trace of
\(u^{-1}D(\theta)u\) as the sum over factors of

\[
\sum_a s_a\theta_a + 2\sum_{s_a\ne s_b} s_a\theta_a |u_{ab}|^2 .
\]

`unitaryLieConeTrace_conj_torusAngleMap_of_isHermitian` rewrites the
correction term for Hermitian \(u\) as

\[
2\sum_{a<p_i\le b}(\theta_a-\theta_b)|u_{ab}|^2 .
\]

`unitaryLieBoostQuadratic` is this quadratic function of the rectangular
block with the row and column angle families as parameters.
`unitaryLieConeTrace_conj_torusAngleMap_eq_boostQuadratic` uses the row
and column subtypes for the two signs.

The identities follow from the signature equation and cyclicity of trace.
Lean rewrites the Hermitian coordinate of the conjugate as
\(u^*\operatorname{diag}(s_a\theta_a)u\), cycles the trace, and expands
the diagonal entries. The inverse formula \(u^{-1}=Ju^*J\) gives
\(uJu^*=J\) and hence \(\sum_b s_b|u_{ab}|^2=s_a\). Multiplying by
\(s_a\) shows that the ordinary sum of squares in row \(a\) is one plus
twice the sum in columns of opposite sign. For the Hermitian formula,
Lean exchanges the two indices in the negative-row contribution and
uses \(|u_{ba}|=|u_{ab}|\).
