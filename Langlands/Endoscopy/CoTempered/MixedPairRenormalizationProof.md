# Changing the reference pair for the mixed twisted operator

`mixedPairRenormalization` proves `MixedPairRenormalizationStatement`.
This is the change of normalization in the
proof of Proposition 4.5.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §4.5. The underlying induction stays on `hat × low`
throughout. Only the pair used to normalize the operator changes, from
`(hat, low)` to `(hat, tgt₀)`.

The proof applies `mixedPairRenormalizationReduction` to two scalar results.
Write $N/D$ for the old normalizing factor and $N'/D'$ for the new one,
both evaluated at $(z,0)$. Since each factor divides the same unnormalized
family, the multiplier that takes the old operator to the new one is the
old factor divided by the new one. On a punctured neighborhood of zero,
`mixedPairFactorRatio` identifies this quotient as

$$
\frac{N D'}{D N'} =
\frac{r_{\operatorname{diagonalA}(X_k)}(z)}
     {r_{\operatorname{swapRep}(X_k)}(z)},
$$

where $r_B$ denotes `MixedSign.normalizer` with last block $B$.
Each $r_B$ is the inverse of a product of modified gamma factors.
Consequently the gamma product for `tgt₀` appears in the numerator and
the one for `low` in the denominator.

The second result, `mixedNormalizerRatioSign`, uses parity to obtain an
extension with value $1$ or $-1$. Uniqueness of the extension value
identifies this sign with the given $c_0$.

To evaluate the quotient even when the displayed denominator vanishes at
zero, the reduction uses `exists_regular_ratio`. It represents the
quotient by regular functions $a,b$
with $aD N'=bN D'$ and with $b\ne 0$ and $a=c_0 b$ at the diagonal
evaluation point. Thus scaling the original presentation by $a/b$
gives a regular presentation with the new normalization, whose value
is $c_0$ times the old value. The maps used to pass to the
twisted operator are linear. Since $c_0\ne 0$, composing $U$ with scalar
multiplication by $c_0$ gives the required linear equivalence $U'$ with
$U'v=c_0\,Uv$ for every $v$.
