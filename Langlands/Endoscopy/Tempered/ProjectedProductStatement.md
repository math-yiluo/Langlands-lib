# Unit weights on the projected endoscopic product

`ProjectedProductStatement` gives the target trace calculation for weak proportionality on the connected tests in AGIKMS, Remark D.2.2. It uses the two separate outer averages from `Generic.ClassicalPacket.productAverage`. It also applies at the identity component sign, where one cannot argue by a strict decrease of both degrees.

Let `P` be the packet-table place of a presented tempered parameter. In the order of `P.pair.split`, fix classical packets $X,Y$ whose full packets at their base Whittaker data are the specified factors. Their `TableChart`s include the two measure identifications, surjectivity of the full pairings, keys for the factors and the restriction data on each fibre of the connected labels. The connected groups carry their specified Haar measures. `ProductData` gives admissibility and irreducibility for the actual external tensor products.

For a smooth compactly supported test $s$ on $X.G\times Y.G$, write $s'$ for `projectPair` applied with the chart involutions. Thus $s'$ averages over the two involutions independently, with the identity allowed. Write $\beta$ for `factorChart`, the product of the two group coordinates with image the product of the identity components. Then
\[
  \operatorname{productForm}(\operatorname{pairExtension}_\beta(s'))
  = \sum_{j,k} \operatorname{tr}((X_j\boxtimes Y_k)(s')).
\]
The full packet distributions on the left have both ambient index divisors. The right side uses product Haar measure and has one term per pair of connected labels. Averaging is essential to this use of the restriction formula. No uniformity of counts of individual restricted summands on arbitrary tests is required.

For a simultaneous comparison with target chart $\delta$, suppose that every smooth test on the target is realized and that the target distribution there is `productForm` after `pairExtension` by $\delta$. There is then a single choice $\chi$ on all smooth product tests with evaluation $s\circ\beta^{-1}\circ\delta$. Its value under the target distribution on input $s'$ is the same trace sum. This last assertion concerns the spectral value and leaves orbital matching as a separate condition.

## Source

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
