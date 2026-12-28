# Evaluating the change of the comparison cocycle on the quotient torus

`RatioPairingStatement` relates the change of the two mapped embeddings to the change of the second factor. Assume the torus correspondence, the two signed scaled systems, compatible orbit choices, and `RootValues.PairedChange` at a rational point $d$ of the quotient torus $U$. Supply models and ambient maps for the two systems and a comparison torus with injective $\iota$. Each family of χ-data with compatible Weil form admits a comparison ratio and a unique second root product. For any two families and any such ratios, the change lifts uniquely to a cochain $\delta$ on the dual of $U$. It is a cocycle. At $d$ its character gives the old second factor divided by the new one, and its inverse gives the reciprocal.

`RatioTorus.FromEmbeddings` requires the ratio $a$ to be formed from representatives of the two embeddings, in the order $G_1,H$. `Measures` requires only $a'(w)=\iota(\delta(w))a(w)$, so the lift is characterized without reference to orbit representatives. In the notation of `IsSecond` the two evaluations are
\[
 \langle\delta,d\rangle=\Delta_{II}(P)/\Delta_{II}(P'),\qquad
 \langle\delta^{-1},d\rangle=\Delta_{II}(P')/\Delta_{II}(P).
\]
`PairedChange` supplies the evaluations for the explicit quotient of orbit products. The point of the statement is to pass to the ratio obtained from arbitrary embedding representatives, including their coboundaries. `FrameMultiplierStatement` gives a setting for the `PairedChange` hypothesis. This calculation uses the torus pairing in `Toral.IsTorusCorrespondence` before passage to the pairing of complexes for the third factor.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.3 pp. 35–37 for the second factor, §4.4 p. 40 for the comparison cocycle, and §4.6 pp. 48–49 for change (4.6.3).
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §2.6 (2.6.3) and §3.5, proof of Lemma 3.5.A, for the change of embeddings and evaluation of the orbit products.
