# The local operator on transported induction spaces

`TransportedActionStatement` concerns the source model for the weak comparison of Arthur §6.4 and Mok §7.4, with the connected test convention of AGIKMS Remark D.2.2. It derives the operator blocks used in `LocalizedWeakStatement` from the representation, operator and scalar integral formulas.

Fix a row $P$ of the packet table and a local test space $S$. Use a continuous group isomorphism $e$ from the source group to the identity component $H$ of the row. The pushforward of the source Haar measure must equal the comap of the full Haar measure along the subgroup inclusion.

## Realization

`TablePlace.OnOccurrences` requires a complex linear isomorphism from the model space to the finite product of the inductions indexed by residual packet occurrences. In these coordinates the representation acts through $e$ and restriction to $H$. On each coordinate the operator is the paired self-intertwiner times the inverse ambient index. The action of each test must integrate the representation against that test for every algebraic linear functional. This condition specifies matrix coefficients before taking traces.

If every evaluation on $S$ is a pullback by $e$ of a Schwartz–Bruhat test on $H$, such a `Simultaneous.Model` exists. Its carrier lies in the maximum of the group, representation and occurrence universes.

## Identification in a given comparison

For a local operator of a `Simultaneous.Place`, suppose `OnOccurrences` holds at the chosen lift. Suppose the source map $\varphi$ realizes the pullback of `outerAverage` on the connected tests. Then `BlocksAt` holds for $\varphi$, using integrated actions on the full group with the averaged tests extended by zero.

If a map $\psi$ of ordered factor tests also preserves matching with $\varphi$ for the zero-extended source tests and has value the product of the two `connectedValue` functions, then `MatchedAt` holds with both factor carriers in the maximum of the representation and occurrence universes. This last assertion requires the transfer and tensor evaluations as inputs. The model constructed in the existence assertion need not be the one specified in a given globalization.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, Lemma 6.4.1, pp. 332–333, (6.4.3–4), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Proposition 7.4.3, pp. 203–204, (7.4.7–9), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
