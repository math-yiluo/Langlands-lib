# Lifting fixed characters to the refined center

`Langlands.Endoscopy.Rigid.centerImageSurjective` proves
[`CenterImageSurjectiveStatement`](RefinedCenterStatement.md). For a valid
`ReductiveObject` with $q:G\to\bar G$ a central isogeny, every Galois-fixed
$s\in Z(\widehat G)$ is `centerImage t` for some $t\in Z(\widehat{\bar G})^+$.
The base field is arbitrary and $K$ is a separable closure.

This is the lifting step in T. Kaletha, *Rigid inner forms of real and p-adic groups*,
Ann. of Math. 184 (2016), §5.3, pp. 598–599, applied there to the endoscopic group.
The proof of Proposition 5.3 on p. 597 supplies the character-module description
used in [`Pairing`](Pairing.md) and [`RefinedCenter`](RefinedCenter.md).
The source is `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`.

## Proof

Write $A=\pi_1(G)$, $B=\pi_1(\bar G)$ and $f=q_*:A\to B$.
The central-isogeny hypothesis gives injectivity of $f$ by
[`fundamentalGroupMap_injective_of_isCentralIsogeny`](../../GroupScheme/AlgebraicFundamentalGroupCentralIsogeny.md).
This uses the scheme-theoretic kernel. The pointwise conditions in
`ReductiveObject.IsValid` alone would allow inseparable maps with noncentral kernel.

`centerImage_surjective_of_injective` now extends the character $s$ of $A$ to
a character $\chi$ of $B$ with $\chi\circ f=s$. This uses
[`Topology.exists_complex_character_extension`](../../Topology/ComplexCharacterExtension.md),
which follows from divisibility of $\mathbb C^\times$ and Baer's criterion.

For $m\in A$ and $\sigma\in\operatorname{Gal}(K/F)$, equivariance of $f$
(`algebraicFundamentalGroupMap`) and invariance of $s$ give

$$
\chi(\sigma f(m)-f(m))=\chi(f(\sigma m))/\chi(f(m))=s(\sigma m)/s(m)=1.
$$

These differences span `augmentationImageRed hX`. Viewing $\chi$ as an integral
linear map to `Additive ℂˣ`, the proof puts this span in its kernel and uses
`Submodule.liftQ` to descend to `YbarPlusRed hX`. The resulting character $t$
restricts along `toYbarPlusRed hX` to $\chi\circ f=s$, as required.
