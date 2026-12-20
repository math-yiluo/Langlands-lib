# Occurrence actions for the local test maps

`TableTraceStatement` gives operator and endoscopic test maps as required in `TableWeakStatement` from finite-rank trace data on the local spaces. It is a derived trace calculation for the two local factors in the product comparison of Arthur (6.4.3–4) and Mok (7.4.7–9), using the connected test convention of AGIKMS Remark D.2.2 and the table normalization of `Classification.LocalIntertwining`.

## The three models

For a family of occurrence spaces $Z_j$, let $D_j$ be given endomorphisms, $w_j$ scalars, and $I_j(f)$ finite-rank integrated actions. An `OccurrenceAction` supplies a common space $V$, maps $i_j,p_j$ with $\sum_j i_j p_j=1_V$, an endomorphism $R$ and test actions $A(f)$. It requires

$$
  p_j R i_j=w_jD_j, \qquad A(f)i_j=i_j I_j(f),
$$

and a realization of the specified value as the finite-rank trace of $R A(f)$ on $V$. The common space is allowed to lie in a different universe from each occurrence space. This permits the direct sum over the packet even when its index type is large.

* For a `TablePlace` $P$, a `LocalPair` $C$ and a source test map $\varphi$, `OperatorModel` uses the full induced spaces indexed by residual occurrences. Here $I_j(f)$ is the table's integrated action on the zero extension of the averaged test, $D_j$ is the paired self-map and $w_j$ is the inverse ambient `kind.index`. The specified value is $C.\mathrm{op}(\varphi(f))$.
* Each `FactorModel` uses the actual packet on the indicated endoscopic factor and its integrated action on the full test underlying a connected test. The endomorphism $D_j$ is the identity. The weight is the inverse factor index times the occurrence pairing at the Arthur element, exactly as in `ECR.Spectrum.connectedValue`. This leaves the two factor indices separate and does not require triviality of the Arthur elements.

## Conclusion

The operator model alone implies `P.OperatorTests C φ`, which suffices for the local operator identification at an auxiliary place. Now suppose the stable functional on the image of a map $\psi$ from ordered test pairs is a product of two functions with the respective factor models. Assume also that matching of the zero extension of $f$ with the pair $h$ at the fixed embedding implies matching of $\varphi(f)$ and $\psi(h)$ in $C$. Then `P.Realizes C` holds.

These are three separate calculations. The stable functional is evaluated only on the tensor test map. Neither a relation between the two sides of the comparison nor a transfer existence theorem is among the conclusions.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, Lemma 6.4.1, pp. 332–333, (6.4.3–4), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Proposition 7.4.3, pp. 203–204, (7.4.7–9), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
