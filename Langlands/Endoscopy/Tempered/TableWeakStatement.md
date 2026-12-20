# Weak proportionality on a tempered packet-table row

`TableWeakStatement` specializes restricted comparison to the endoscopic clause of `Classification.PacketTable.Transfers.Operators.ALIR` with a scalar still present. It is a conditional version of the input to AGIKMS Theorem D.2.1. The separation by components and local tests follows the pattern of Arthur (6.4.3–4) and Mok (7.4.7–9). The table formulation, resolution of the operators, and hypotheses on test maps are derived criteria.

## Local data

A `TablePlace` fixes a packet table $B$, transfers $D$, operators $R$, a row $x$, a presentation $p$ and a word $z$. Thus the lift, normalized operators, extensions and pairing in `R.selfMap` are fixed, as are all test measures. Write $s_0=p.\mathrm{component}(z)$ and $s=s_0+s_\psi$. At the distinguished place assume `B.Presents x`, temperedness of the input class and membership of $s_0$ in `family.plus`. Hence $s=s_0$. This is the connected component condition in the table. Applying the calculation to Remark D.2.2 requires taking the word from the connected normalizer and checking this condition.

Write $H$ for the open identity subgroup of the ambient group on this row, $E$ for extension by zero from $H$, and $f^{\rm av}=(f+f\circ c^{-1})/2$. `Detection` requires the continuous automorphism $c$ to be conjugation by $\epsilon^{-1}$ and preserve the restricted Haar measure. The identity is allowed. It also supplies the hypotheses for `TableOperatorDetectionStatement`. In particular the restricted inductions admit an equivariant resolution whose diagonal blocks vanish or identify with specified endomorphisms of finitely split admissible representations. Exactly one tag has a Whittaker line for the indicated subgroup and character, all other tags have zero Whittaker space, and the generic tag occurs with surjective endomorphism.

`OperatorTests` realizes the operator on $E f^{\rm av}$ through a map from tests on $H$ to the local source tests. `Realizes` additionally realizes the product of the two connected values for the fixed ordered pair `D.E x s₀` on a map of target tests. Matching of $E f$ with a tensor for the chosen embedding must imply matching of their images. These hypotheses specify each local value separately and require no proportionality between them. The local comparison can have a larger target space than the pure tensors. There is no assumption that each $f$ admits a single matching pure tensor.

## Global hypotheses and conclusion

Take a `RestrictedComparison` with a selected component $x_0$. Require `Summed`, `Factors` and `Transfers` for the whole component set. For $x_0$ require `Detection` and `Realizes` at the distinguished place, and `Detection` and `OperatorTests` for some table at each retained finite auxiliary place. Assume the archimedean factors realize a `LeviTests` family on decomposable tests, with nonempty local test spaces, independent local traces, injective component coordinates and coverage of all dual labels.

`TablePlace.Weak` gives one $e\in\mathbb C^\times$ such that for **every** ambient test $f$ with `Support` at $s$ and **every** ordered connected test pair $h$ matching $f$ for `D.E x s`,

$$
  (D.E\ x\ s).\mathrm{value}(h)=e\,R.\mathrm{value}(p,z,f).
$$

The right side uses the inverse ambient `kind.index` and the sum over all residual occurrences. The left side uses the product of the two inverse indices through `connectedValue` on each factor. These are the table conventions, including at dimension zero. Identification with a particular connected packet and its indices requires verifying the corresponding occurrence counts and local normalizations. The statement leaves the construction of the global comparison, real trace data, test maps and operator resolutions as hypotheses. It neither identifies the scalar nor asserts the ambient packet expansion.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, Lemma 6.4.1, pp. 332–333, (6.4.3–4), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Proposition 7.4.3, pp. 203–204, (7.4.7–9), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
