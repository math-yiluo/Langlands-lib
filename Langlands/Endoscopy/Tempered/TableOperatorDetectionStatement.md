# Detecting the table operator on averaged connected tests

This is a sufficient condition for the local operator factor in a restricted product comparison to be nonzero. It concerns the operator side of the separation in Arthur (6.4.3–4) and Mok (7.4.7–9). The normalization and connected tests are motivated by AGIKMS Remark D.2.2. The resolution below is a derived linear algebra criterion. In particular, the character comparison in Remark 1.6.2 does not by itself identify the blocks of a paired intertwining operator.

Fix a presentation `p` in a packet table, a word `z`, and the operator data `R`, including the normalizations and extensions. Write $H$ for `residualGroup B x`, the open identity component of the **ambient** row at `x`. Restrict its Haar measure by comap. Write $E$ for extension by zero from $H$ and $N$ for the ambient row's `kind.index`. The distribution is `R.value p z`, with the sum taken over **occurrences** of the residual packet. The multiplier is $1/N$ even if the same support class occurs repeatedly. This statement uses the table normalization throughout. For the point-group convention see `Classification.PacketTable` in `LocalIndex` and `LocalIndexStatement`, in particular the correction at the zero-dimensional split even row.

Take a measure preserving continuous automorphism $c$ of $H$ induced by $h\mapsto\epsilon^{-1}h\epsilon$ in the ambient group. Use $f^{\rm av}=(f+f\circ c^{-1})/2$. The identity is allowed. For an involution this gives invariant tests.

For each residual occurrence $b$, `restrictedInd` is the full induction restricted to $H$ and `occurrenceMap` is the paired self-map. `BlockResolution` requires admissibility, equivariant inclusions and projections resolving the identity, and an admissible representation on each piece. A diagonal block with tag `none` must vanish. A block tagged `some d` must transport by a representation equivalence to $T_d$ on the given admissible $Y_d$. Let $m_d$ count all blocks tagged by $d$ across the entire family. No irreducibility of $Y_d$ is imposed.

`TableOperatorDetectionStatement` first asserts, for every test $f$ on $H$,

$$
 R.value(p,z,E f^{\rm av})=R.value(p,z,E f)
 = N^{-1}\sum_d \operatorname{tr}(Y_d(f)\,m_d T_d).
$$

Next suppose all $Y_d$ have finite splittings as in `Splitting`. For a common subgroup and character assume there is exactly one index $d_0$ with nontrivial Whittaker space, that this space has dimension one, that a block tagged by $d_0$ occurs and that $T_{d_0}$ is surjective. Then some $E f^{\rm av}$ gives a nonzero table value. The scalar on the Whittaker line is unspecified.

Application to Remark D.2.2 requires a word from the connected normalizer and verification of the operator resolution and generic hypotheses for the local data. This statement does not assert these inputs or transfer of the tests.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, Lemma 6.4.1, pp. 332–333, (6.4.3–4), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Proposition 7.4.3, pp. 203–204, (7.4.7–9), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Remarks 1.6.2 and D.2.2, pp. 22–23 and 182, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
