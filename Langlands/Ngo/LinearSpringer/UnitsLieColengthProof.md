# Lie colength for units of the spectral order and its normalization

`Langlands.Ngo.LinearSpringer.unitsLieColength` proves `UnitsLieColengthStatement`.
Let $k$ be any field, $O=k[[t]]$, and $B=O[x]/(P)$ for a monic polynomial
of positive degree with separable generic fibre. Its normalization $B^\flat$
has an $O$-basis indexed by `Fin P.natDegree`.

For every pair of bases of $B$ and $B^\flat$ indexed by `Fin n` and `Fin m`,
let $J$ and $J^\flat$ be the corresponding unit group schemes over $O$.
The map induced by $B\to B^\flat$ has Lie cokernel of finite length, with

$$\ell_O\big(\operatorname{coker}(\operatorname{Lie} J\to
\operatorname{Lie} J^\flat)\big)=\dim_k(B^\flat/B)=\delta.$$

The Lean proof applies
[unitsLieColength_of_spectral](UnitsLieColengthOfSpectral.md) to
[spectralOrder](SpectralOrderProof.md) and
[spectralNormalization](SpectralNormalizationProof.md). The rank of the
normalization gives the basis. The linear equivalence `lieCokernelEquiv`
identifies the Lie cokernel with the quotient $B^\flat/B$, so the
normalization colength calculation applies to every choice of bases.

The right side is Serre's invariant in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.6.3, p. 46. Compare the geometric calculation using the
Néron model in §3.8, pp. 48–49 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The Lean statement concerns the two unit group schemes directly.
