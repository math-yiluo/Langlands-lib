# The parameter of the auxiliary character

`ZParameterStatement` constructs the continuous cocycle $b$ of a z-pair in the dual of the central kernel, independently of the section of the endoscopic extension. It identifies the lifts at which this cocycle takes value one and computes its change when the embedding is multiplied by a central function.

## Realization and Galois action

Use the hypotheses of [ZProjectionStatement](ZProjection.md). Write $p:\mathcal H\to W$ for the source projection and $s:W\to{}^LH_1$ for the fixed splitting of the target. The [z-pair map](ZPairMatrix.md) $f=\xi_{H_1}$ is over $W$ and restricts to the given inclusion $i$ of $\widehat H$. Let $\sigma:W\to\operatorname{Gal}(E/F)$ be a homomorphism, with the Weil map as the intended example. `newAction` and `centralAction` use the Galois actions on $\pi_1(H_1)$ and $\pi_1(Z_1)$ respectively. `RespectsGalois` means that conjugation by $s(w)$ on the new centre acts on its characters by the specified Galois action. On complex points the action is precomposition by $\sigma(w)^{-1}$.

## Definition and properties

For $x\in\mathcal H$ over $w$, `Hom.component` is $f(x)s(w)^{-1}\in\widehat H_1$. The condition `Hom.Induces` characterizing `Hom.parameter` is

$$
 b(w)=\pi\big(f(x)s(w)^{-1}\big)
$$

for **every** such $x$, with $\pi$ the projection to $\widehat Z_1$. Taking $x=c(w)$ for a section gives the dual component of the KS composite $W\to\mathcal H\to{}^LH_1\to{}^LZ_1$. The statement asserts this condition and uniqueness, continuity for the evaluation topology, and the [dual cocycle law](../TransferFactor/DeltaIIITwo.md). The value is one exactly when the component lies in the image of $i$.

If a second embedding over the same realization has the form $g(x)=j(\nu(w)) f(x)$, with $j$ the embedding of the upstairs centre, then $b_g(w)=r(\nu(w))b_f(w)$ for the restriction $r$ to $\pi_1(Z_1)$. The result concerns the parameter common to the two corrected conventions. Passing to a character also requires a choice of normalization of the Langlands pairing.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.2 p. 23, parameter of the z-pair character after Lemma 2.2.A. The lift condition and the twist formula express the composite in matrix coordinates.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.4 p. 14, use of the same parameter in the two pairings.
