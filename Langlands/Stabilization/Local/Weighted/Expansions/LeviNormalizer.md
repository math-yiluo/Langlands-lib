# The operator on the induced representation of the larger Levi

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.4, printed pp. 329–331, form the smooth induction
\(\sigma_H\) from \(Z(H;F)M(F)\) to \(M_H(F)\) and define
\((A_H f)(x)=A f(\gamma^{-1}x\gamma)\). MW start with an irreducible discrete-series
representation and extend it by a central character. Here the ambient
topological group in Lean is the larger Levi. The statement takes as
input any **irreducible admissible complex representation** \(\sigma\) of
the open normal subgroup \(K\), so in the Levi setting the extension to
this subgroup has already been made. The coset of
\(\delta\) generates the finite quotient. Induction uses right
translation and left covariance, with no modulus factor for the
finite-index open subgroup. The parabolic normalization in (6) is a
separate operation.

`LeviNormalizerStatement` combines the period of conjugation with the
cyclic twist orbit on the smooth function space. For some primitive
quotient character \(\kappa\) the disjoint irreducible decomposition has
\(m\) admissible summands. Their restriction lengths are all \(\ell\),
where the nonnegative return times of \(\sigma\) under conjugation are
exactly the multiples of \(\ell>0\), and \(m\ell=[M_H(F):K]\) in the
Levi setting. The first \(m\) powers of twisting by \(\kappa\) number
the summands starting at any of them.

Write \(\alpha=\operatorname{Ad}(\gamma)\), or take any automorphism
trivial on the quotient. For every compatible \(A\) the displayed
formula defines a linear automorphism \(B\) satisfying
\(B\sigma_H(x)=\sigma_H(\alpha(x))B\). Its coordinate maps are
equivalences from the input representation to the pullback of the
output representation. The input-to-output shift \(r\) is constant,
so every coordinate is fixed when \(r=0\), and none is fixed otherwise.
In the pullback-to-twist convention at the end of p. 330 the exponent
has the opposite sign. This is the inducing-space argument for (6),
before applying a normalized intertwiner or taking a trace.
