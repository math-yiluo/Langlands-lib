# Serre's invariant as the colength of the spectral order

`Langlands.Ngo.LinearSpringer.normalizationColength` proves
`NormalizationColengthStatement`. Let $k$ be any field and $P$ a monic
polynomial of positive degree over $O=k[[t]]$ with separable generic fibre.
For the spectral order $B=O[x]/(P)$ and its normalization $B^\flat$,
the quotient $B^\flat/B$ has finite length over $O$ and

$$\ell_O(B^\flat/B)=\dim_k(B^\flat/B)=\delta.$$

The theorem applies
[normalizationColength_of_spectral](NormalizationColengthOfSpectral.md) to
[spectralOrder](SpectralOrderProof.md) and
[spectralNormalization](SpectralNormalizationProof.md). A power of $t$
carries $B^\flat$ into $B$, so the quotient has finite length as a quotient
of a finite module over a truncated power series ring. Restriction to $k$
preserves length because $k$ is the residue field of $O$.

This computes the module length corresponding to Serre's invariant in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.6.3, p. 46
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
