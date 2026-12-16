# The paired character expansion by support class

`Langlands.Endoscopy.Packet.Induction.pairedExpansion` proves
[`PairedExpansionStatement`](InductionStatement.md). Write $I$ for the
occurrences of a [paired packet](Pairing.md), $p$ for its label map,
$S$ for the finite range of $p$, and $q:I\to S$ for `P.toSupport`.
For $u\in B$ put $e_i=\langle u,i\rangle$, the value of `P.pairing i` at $u$.
For any complex scalar $d$ and family of functions $\Theta_s$ on `Test`,
the equality of functions is
\[
 d\sum_{i\in I} e_i\Theta_{q(i)}
 =d\sum_{s\in S}\left(\sum_{i\in I,\ p(i)=s.\mathrm{val}} e_i\right)\Theta_s.
\]

The proof unfolds `ScalarComparison.expansion` and keeps the factor $d$
outside both sums. `Fintype.sum_fiberwise` partitions the left sum by
$q(i)=s$. For each $s$, this condition is equivalent to $p(i)=s.\mathrm{val}$
by `Subtype.ext_iff`. Thus `Equiv.subtypeEquivRight` identifies the fibre
of $q$ with `P.Fiber s.val` by keeping the occurrence $i$ unchanged.

On the right, `Finset.sum_smul` distributes the coefficient `P.fiberSum s.val u`
against $\Theta_s$. Now `Fintype.sum_equiv` compares the terms along the
fibre equivalence. The equality $q(i)=s$ replaces $\Theta_{q(i)}$ by
$\Theta_s$, while the weight remains $e_i$. In particular two occurrences
with the same label and opposite weights cancel. The argument requires
neither constancy of the pairing on a fibre nor linear independence of the
functions.

This is the regrouping in the last display on p. 31 of the proof of
Lemma 1.10.2 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
There $d=[G:G^\circ]^{-1}$ and the pairing is evaluated at $s_u$.
The endoscopic character relation supplies the occurrence expansion in
that application. The finite identity here starts from that expansion.
