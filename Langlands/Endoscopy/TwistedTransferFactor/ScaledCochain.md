# The cochain of a system of scaled roots

`ScaledCochainStatement` states that the orbit cochains of a change of Weil χ-data at unscaled norms are dual cocycles. For any multiplicities giving a signed injection on their positive support, the product of the orbit cochains on the image is a dual cocycle equal to the product of those unscaled cocycles raised to their respective multiplicities.

Let $R$ be the common root set. Assume $x\mapsto N(x)$ on $R$ and $x\mapsto m(x)N(x)$ on the positive support of $m$ satisfy the [signed injection conditions](NormIndices.md). The target lattice has a Galois invariant integral pairing with a second lattice $Y$. The group $W$ acts through a homomorphism to the Galois group. The cochains take values in $\operatorname{Hom}(Y,\mathbb C^\times)$.

`OrbitChoices` collects the choices $\Lambda,S,v_0,v_1$ of [Langlands–Shelstad §2.5](../TransferFactor/ChiEmbedding.md). For $\zeta=\chi'/\chi$, `unscaled` at $x\in\Lambda$ uses the root $N(x)$ and the character $\zeta_x$ in the orbit cochain. The formula `orbitCochain` only reads that character, so it may be supplied as a constant family. `imageProduct` uses the characters and representatives [transported](SignedTransport.md) to the scaled image. It satisfies

$$
 C_m=\prod_{x\in\Lambda} c_x^{m(x)},\qquad c_x=\operatorname{unscaled}(x).
$$

The identity is at the level of cochains for the indicated compatible choices. It follows from equality of the stabilizers and linearity of the exponent in each tensor point in the LS construction. The cocycle assertion is algebraic. The calculation supplies the separate products for the two embeddings in the KS comparison, before passing to a quotient or evaluating a pairing.

## Sources

- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§2.5–2.6, construction of the cochain and (2.6.3) for a change of χ-data.
- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.6 pp. 48–49, multiplicities in the comparison (4.6.3).
