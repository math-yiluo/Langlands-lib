# Length and units of the truncated normalization

`Langlands.Ngo.LinearSpringer.dimensionLength` proves `DimensionLengthStatement`.
Let $P$ be monic of positive degree over $O=k[[t]]$ with separable generic
polynomial. Write $B=O[x]/(P)$ and $B^\flat$ for its normalization.

Some $t^N B^\flat$ lies in $B$. For **every** such $N$, put
$Q=B^\flat/t^N B^\flat$ and let $T$ be the image of $B$ in $Q$. Then $Q$
has finite length over $O$ and

$$\ell_O(Q)=\ell_O(T)+\dim_k(B^\flat/B).$$

Reduction maps $(B^\flat)^\times$ onto $Q^\times$, and the preimage of
$T^\times$ is the image of $B^\times$.

The proof applies [dimensionLength_of_spectral](DimensionLengthOfSpectral.md)
to [spectralOrder](SpectralOrderProof.md) and
[spectralNormalization](SpectralNormalizationProof.md). Clearing denominators
on a finite generating set gives the exponent. The identification
$Q/T\simeq B^\flat/B$ gives the formula by additivity of length. For positive
$N$ the ideal of reduction lies in the Jacobson radical, so units lift.
For $N=0$ the quotient ring is zero. The inclusion $t^N B^\flat\subseteq B$
detects membership in $B$ for both a unit and its inverse.

These are the algebraic ingredients of the dimension calculation in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§3.6.2–3.6.3, p. 46
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
They hold over any field $k$. The geometric identification with the neutral
component of the local Picard group is outside this theorem.
