# The adelic transfer factor

The definition is that of Langlands and Shelstad, *On the definition of
transfer factors*, `langlands-shelstad-1987-definition-transfer-factors`,
SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
§6.3, immediately after Lemma 6.3.B. It uses the order of the pairings in
(6.3.2). The namespace is `Langlands.Endoscopy.TransferFactor.Global`.

For the inner twist `p` and global transfer data `E`, a `Reference p E` is a
pair $(\bar\gamma_H,\bar\gamma_G)\in H(F)\times G(F)$ with
$\bar\gamma_H$ a strongly $G$-regular adelic image of the diagonal of
$\bar\gamma_G$. With $r$ this reference pair, `deltaWith p E r γH δ` is
$$
 \frac{d(\bar\gamma_H,\bar\gamma_G)}{d(\gamma_H,\delta)},\qquad
 d(\gamma_H,\delta)=\langle\mu_T,s_T\rangle.
$$
`deltaA p E γH δ` uses a chosen reference pair when one exists and is zero
when there are none. `d` takes a witness of `HasDValue` from `GlobalEmbedding`
when available and returns zero otherwise. On the intended locus the value
comes from the component of the invariant restriction of $s_T$ to the dual of
$T_{sc}$, as in `GlobalInvariant`.

`d_eq` identifies this choice with any witness under uniqueness.
`d_eq_dAt` compares with the fixed embedding formula of `AdelicFactor` when
the full graph has a unique value and the embedding has a value. The
converse direction of `d_eq_zero_iff` and `HasDValue.image` give vanishing
outside the image locus. Since division by zero gives zero in Lean,
`deltaWith_of_not_image` and `deltaA_of_not_image` follow. The branch with no
reference is `deltaA_of_no_reference`. Existence of pairing witnesses on
images, uniqueness and independence of the reference are separate claims.
