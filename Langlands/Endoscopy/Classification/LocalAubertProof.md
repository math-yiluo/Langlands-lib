# The Aubert calculations applied to one table packet

`localAubert` proves [LocalAubertStatement](LocalAubertStatement.md). It is the finite part of the proof of Theorem 5.4.1 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, pp. 102–103. That proof compares the signed sum over the exchanged packet with the virtual characters of the Aubert duals and then applies transfer. Here the transfers, the sign identity of Proposition 5.1.2 and the character comparison are the hypotheses of the statement. The proof combines them with the finite identities of `ECR.AubertData` for the packet that the [local table](LocalSystem.md) assigns. All three conclusions concern this table packet $B.\mathrm{packet}(x)$, with $x$ the key of $(G,\psi)$.

Write $P=B.P(x)$, $q$ for the quotient map onto the full component quotient, $\beta$ for `InfinitesimalData.beta` of the [Aubert family](LocalAubert.md) $U$ and $X$ for its row at $x$. For a representative $s$ let $P_+(s)$ and $P_-(s)$ be the two halves of the splitting and $c(s)$ the correction character of `AubertRow.data`, evaluated at $q(s)$.

## Finite lemmas

* `PacketTable.distribution_of_matches`. If two packets on $P$ agree up to an equivalence of occurrences preserving labels and characters, then `Spectrum.distribution` takes the same value on them at every representative and test. Reindex the sum with `Equiv.sum_comp`.
* `PacketTable.character_sign`. A character $\chi$ of the component quotient satisfies $\chi(q(s))=\pm1$. Indeed $s+s=0$ in $A=(\mathbb Z/2)^I$, so $\chi(q(s))^2=\chi(q(s+s))=1$.
* `AubertRow.distribution_eq` and `AubertRow.connectedValue_eq`. `Assigned` matches $X.\mathrm{packet}(J)$ with the table packet. By construction $X.\mathrm{packet}(J)$ is the packet of `AubertRow.data`. Together with `distribution_of_matches`, `AubertData.distribution` gives, on every test allowed at $s$,
  $$[G:G^\circ]^{-1}\sum_j \langle q(s+s_\psi),j\rangle\,\Theta_{\pi_j}(f)=c(s)\,\beta(P)\,A_x(s,f),$$
  with $A_x$ the virtual sum `AubertRow.sum`. On connected tests, `AubertData.connectedValue` gives the connected value $\beta(P)\,A_x(0,h)$.
* `AubertRow.correction_mul`. With the classes `R.classes` and the comparisons `good` and `bad` of the row, `AubertData.correction_mul_blockSign` reads $c(s)\,\beta(P)=\beta(P_+(s))\,\beta(P_-(s))$. Its block sign is $\beta$ by definition.
* `AubertRow.correction_mul_self`. $c(s)^2=1$ by `GoodFamily.overlapCharacter_sq`.
* `AubertRow.beta_factor`. For a factor $F$ of $P$ twisting a multiset $M$, the twist condition of `InfinitesimalData` gives a duality-compatible permutation of classes. `AubertData.blockSign_factor` then gives $\beta(F.\mathrm{param.blocks})=\beta(M)$.
* `AubertFamily.cast_connectedValue` and `AubertFamily.side_connectedValue`. A side $d$ of a splitting carries a key $y$ with an identification $B.P(y)=F.\mathrm{param}$. `PacketTable.endoscopic` transports the table packet at $y$ along this identification. Substituting it, the connected value of the transported packet is $\beta(B.P(y))$ times `sideSum`. This uses the hypotheses at $y$, which lies in the degree range by `Closed`.

## Proof of `localAubert`

Fix the data and hypotheses of the statement. `Assigned` at $x$ gives an equivalence $e$ from the old occurrences to the table occurrences.

**Prescribed pairing.** The equivalence $e$ sends the label of $j$ to the Aubert dual of the old label. Its character at $q(s)$ is $c(s)\,\langle q(s),j\rangle_{\rm old}$, the value of $X.\mathrm{packet}(J)$. The values of $\beta$ are powers of $-1$, so $\beta(P_+(s))\beta(P_-(s))\neq0$. From $c(s)\beta(P)=\beta(P_+(s))\beta(P_-(s))$ and $c(s)^2=1$ one gets
$$c(s)=\frac{\beta(P)}{\beta(P_+(s))\,\beta(P_-(s))},$$
which is `Prescribed`.

**Character relations.** `Presents` is part of the local system. Each value of the table character on a representative is $\pm1$ by `character_sign`. For (ECR1) take a twisted test $\tilde f$ and a matching connected test $h$. `Normalized` gives $\tilde\Theta(\tilde f)=\beta(P)\,T(\tilde f)$. `Principal` gives $T(\tilde f)=A_x(0,h)$, and $\beta(P)A_x(0,h)$ is the connected value of the table packet.

For (ECR2) at $s$, take an allowed test $f$ and a matching pair $(h_+,h_-)$ for the chosen factors with keys $y_\pm$. By `side_connectedValue` the value of the endoscopic distribution is
$$\beta(B.P(y_+))\,\mathrm{sideSum}_+(h_+)\cdot\beta(B.P(y_-))\,\mathrm{sideSum}_-(h_-).$$
`Side.eq` and `beta_factor` give $\beta(B.P(y_\pm))=\beta(P_\pm(s))$. On the other side, `distribution_eq` and `Endoscopic` give
$$c(s)\,\beta(P)\,A_x(s,f)=c(s)\,\beta(P)\,\mathrm{sideSum}_+(h_+)\,\mathrm{sideSum}_-(h_-).$$
The two agree because $c(s)\beta(P)=\beta(P_+(s))\beta(P_-(s))$.

**Multiplicity freedom.** Apply `TemperedInput` at $G$ itself to the tempered source $\varphi$ of the row. Its `TemperedSubset` part makes the labels of the table packet at $(G,\varphi)$ injective, as in `PacketTable.subset_iff`. The character relations at $\varphi$ are not used. Let two table occurrences, written $e(j)$ and $e(k)$, have equal labels. Then the Aubert duals of the old labels of $j$ and $k$ agree, and so do the old labels, since the duality is injective. The old labels are the tempered labels transported along an equality of groups. This transport is injective, so the tempered labels of $j$ and $k$ agree and $j=k$.

The proof uses no intertwining relation, unitarity or character relation of the tempered source. `Assigned`, `Star` and `Virtual` are used at $x$ and at the keys of the two chosen factors. `Principal`, `Normalized` and `Endoscopic` are used at $x$ only.
