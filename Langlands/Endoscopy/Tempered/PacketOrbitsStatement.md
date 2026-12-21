# The ordered packet embedding on connected tests

`PacketOrbitsStatement` specializes the orbital comparison to the two `Generic.TableChart`s at their base Whittaker data. It uses a single matching law at the embedding `P.pair.xi` for the component of the given word. It is a derived local criterion for the transfer step in the weak proportionality of Arthur §6.4 and Mok §7.4, with the connected qualification of AGIKMS Remark D.2.2.

## Matching and target values

Fix the table place $P$ with its source Haar measure and a measure-preserving outer involution $C=P.c$. Let $\beta$ be `factorChart` for the two classical packet charts, with the positive group first. Equip the product of their groups with the product of their measures. For smooth compactly supported tests $f,s$ on the source identity subgroup and this product, `chartMatches` means that the packet transfer matches the extension by zero of $f$ to the extension by zero of $s$ through $\beta$. This uses the specified embedding of the split and the given normalizations.

Take `PacketRows` at the simultaneous place and index. Its chart $e$ identifies the source with $P.H$ and $\delta$ identifies the target with the ordered identity subgroup. The source and target measures are transported by $e$ and $\beta^{-1}\delta$ respectively. The source satisfies `OnOccurrences`. The imposed source actions in this chart send a point to itself or its image under $C$, and all invariant smooth tests are realized. All smooth target tests are realized. At the given measure the target distribution on these tests agrees with a linear functional. On the restriction via $\delta$ of every pure packet product the functional has the product of the two prescribed connected packet values.

## Orbital data

The lists $A_\gamma,B_\gamma$ on the source and product are related to the localized transfer and stable lists by `Orbits.Coordinates` in the same charts. Require the equality of their raw sums for all `chartMatches`. Under $C^{-1}$ each source list moves to a list at a regular index where the target sums on the restricted pure products agree with the original ones. For the two target factor involutions take source automorphisms $(C,C),(C,1)$ or $(1,C)$. For each such paired action, transport by the inverse automorphisms must identify both lists in orbital coordinates with those at a common new regular index. The index may depend on the factor. These are conditions on the actual rational classes, weights and centralizer measures.

## Result

For any matching relation implying `chartMatches`, a single source test map satisfies `SourceAt` and `ProjectedAt` with multiplier one. This includes the chart relation itself. In particular the target distribution is then identified on every smooth test, and the same charts work for pure matches and for the independently averaged target. The hypotheses concern the local models and matching data. They do not assert a proportionality between the two spectral distributions.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, §6.4, pp. 330–333, (6.4.1–4) and Lemma 6.4.1, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Propositions 5.7.4 and 6.4.5 and §7.4, pp. 202–204, (7.4.4–9), Propositions 7.4.1 and 7.4.3 and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
