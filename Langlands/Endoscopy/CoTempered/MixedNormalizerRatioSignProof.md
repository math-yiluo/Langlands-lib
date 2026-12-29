# The sign of the mixed normalizer quotient at zero

`mixedNormalizerRatioSign` proves `MixedNormalizerRatioSignStatement` in
[MixedPairFactorRatio](MixedPairFactorRatio.md). It shows that any prescribed
holomorphic extension of the quotient has value $c_0\in\{1,-1\}$ at zero.

Fix the family $X$, index $k$, lift, character and measure. Write $N(B,z)$ for
`MixedSign.normalizer` with these data, $\widehat X_j$ for `swapRep (X j)` and
$X_k^A$ for `diagonalA (X k)`. Let ${}^c B$ denote `MixedCross.conjRep lift B`,
which acts trivially in the untwisted case and uses the chosen Weil lift in the
quadratic case. Each normalizer is an inverse product, so the swapped block
occurs in the numerator on the gamma side. With $\gamma$ denoting
`MixedCross.gamma`, `MixedSign.normalizer_div_normalizer` gives

$$
Q(z)=\frac{N(X_k^A,z)}{N(\widehat X_k,z)}
=\prod_{j\ne k}\frac{\gamma(\widehat X_j,{}^c\widehat X_k)(z)}
                       {\gamma(\widehat X_j,{}^c X_k^A)(z)}.
$$

The proof applies `MixedSign.normalizer_div_extendsAtZero` from
[MixedNormalizedRatio](MixedNormalizedRatio.md) to the common parity hypothesis.
This result gives an extension of $Q$ with some value $a\in\{1,-1\}$. It uses
parity to obtain conjugate self-duality of both tensor parameters in each
factor. Their infinitesimal parameters agree because evaluating both copies
of $\mathrm{SL}_2$ at the same norm element gives the same result after
interchange or diagonal restriction. Thus the gamma quotient lemma applies
factor by factor. The temperedness, shape and dimension bounds in the statement
play no role in this step.

The given extension with value $c_0$ and the one with value $a$ both agree
with $Q$ on a punctured neighborhood of zero. By continuity their values at
zero are limits of the same function along that neighborhood.
`ExtendsAtZero.unique` therefore gives $c_0=a$, and rewriting by this equality
proves the disjunction. This argument requires no evaluation of any individual
gamma factor at zero.

The gamma quotient lemma and its application to the change of normalization
are Lemma 1.7.3 (p. 26) and the proof of Proposition 4.5.2 (p. 96) of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
