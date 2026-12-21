# Connected constituents of the ordered stable distribution

`OrderedBlocksStatement` identifies the diagonal blocks required in `SelectedTraceStatement` on the target side. The normalization is that of AGIKMS, Remark D.2.2. The result is a restriction calculation for the two factors of `TablePlace.pair`. It uses the smooth test realization and target distribution identification of `TablePlace.orderedTests`.

## The selected families

Write $L,R$ for the ordered local groups, $H_L,H_R$ for their algebraic identity components on local points and $q_L,q_R$ for the two ambient indices in `targetIndex`. For each component, `restrictedHaar` is the pullback of ambient Haar measure by the subgroup inclusion. Assume local compactness and second countability for the components and the Haar property for both pullbacks. Take the product measure on $H_L\times H_R$. Both factor parameters must have zero Arthur element.

Choose finite families $C,D$ of admissible irreducibles on $H_L,H_R$. A `FactorSelection` on either side supplies admissibility and a `Splitting` of the restriction of every full packet occurrence. Each summand has a tag and an equivalence to the corresponding selected representation. Count the pairs consisting of a full occurrence and a summand with tag $j$ by $n_L(j)$, and likewise by $n_R(k)$. Repetitions count separately. `orderedCharacters` uses the admissible irreducible external products $C_j\boxtimes D_k$ in this order.

## Smooth tests and normalization

Let $T$ be the localized transfer and $\delta$ the chart from its target to the subgroup `connectedPair` in the full product. Assume all smooth tests are realized by the target evaluation map. Assume also that the target distribution at its given measure evaluates a smooth test by `productForm` on `pairExtension` in this chart. Here `productForm` is the tensor of the two normalized full packet distributions at component zero.

The conclusion supplies a map $\chi$ on product tests $t$ whose evaluation is $t\circ\mathrm{pairChart}\circ\delta$. The map `pairChart` simply separates the two subgroup coordinates. For every positive integer $m$, `StableBlocks` holds for $T(\chi(t))$ with this same map and the weights

$$
 w_m(j,k)=\frac{n_L(j)n_R(k)}{m}.
$$

Thus the grouped coefficient before index division is $m w_m(j,k)$. After the factor $1/(q_L q_R)$ in the block model the coefficient is $n_L(j)n_R(k)/(q_L q_R)$. In particular the choice $m=q_L q_R$ retains these normalized coefficients as the weights. If all the multiplicity products equal $m$, the selected weights are one. This calculation neither imposes that uniformity nor infers regular transfer matching from the spectral identification.

## Source

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
