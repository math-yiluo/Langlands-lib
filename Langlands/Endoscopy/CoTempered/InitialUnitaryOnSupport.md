# Exponent-zero identities on the support of induction

`InitialIsolatedSplit S j b F I t` in [InitialUnitary](InitialUnitary.md)
describes one first induction at a missing
class $b$. The inducing member $t$ is fixed. It asks for a sum of two basis
classes $I[t]=[x]+[y]$, opposite values at $(b,1)$, and the bounds
$[t]\le F[x],F[y]$ from reciprocity. In an application the absence of $b$
and the conditions on $t$ are separate hypotheses. Here $I$ is the induction
operator and $F$ the exponent-zero Jacquet projection on a self-dual line.

This is the split input in [`InitialRankOneOnSupport`](InitialExchangeOnSupport.md) for the
argument of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Lemma 7.2.2(2)–(3) on pp. 122–124, using Definition C.2.1 on p. 167 and
Remark C.4.6 on pp. 176–177. Compare the final isolated class in the proof of
Atobe–Mínguez, *The explicit Zelevinsky–Aubert duality*, Proposition 5.4,
p. 398, `atobe-minguez-explicit-zelevinsky-aubert-2023-pdf`, file
`Atobe-Minguez--The explicit Zelevinsky-Aubert duality--2023.pdf`, SHA-256
`fb3a6000cebd62e961b83a2db76cff779d171b945c6ec779a576cbadbf1b59b7`.
The latter argument treats split odd special orthogonal and symplectic groups.
The implications here use the indicated laws as hypotheses.

* `InitialRankOneOnSupport.atMember` gives the splitting and the alternating identity
  together for a specified constituent of induction from a discrete member
  lacking the class. This is the form used when removing the last pair.
* In [InitialUnitary](InitialUnitary.md), `InitialZero.of_unitaryLine` obtains the residual member and the coefficient
  $m>0$ of the divided power from `UnitaryLine.selfDual`. For
  $k=\lfloor\mathrm{mult}(b,1)/2\rfloor$ it uses $n=k!m>0$ in
  [`InitialZero`](InitialReduction.md), cancels the deletion of $2k$ copies of
  $(b,1)$ and keeps agreement on the residual generators and vanishing at
  order $k+1$. This includes $k=0$. The value of $m$ beyond positivity plays
  no role.
* `InitialRankOneOnSupport.of_unitaryLine` uses positive even multiplicity to find a
  pair and applies `UnitaryLine.remove`. This sufficient criterion assumes
  splitting at every isolated discrete input and the alternating identity
  at each member occurring in the induction. It specializes the splitting
  to those members to obtain `InitialRankOneOnSupport`.
* In [InitialUnitary](InitialUnitary.md), `InitialIsolatedSplit.branches` assumes the implication
  [`SplitUnitaryStatement`](../ECR/SplitUnitary.md), the unitary line,
  pair restriction, square-one generator values and absence of $(b,1)$ from
  $t$. Both first summands contain the new block by pair restriction. If the
  labels coincided, the common value would equal its negative and so vanish,
  contradicting its square being one. Applying the split implication gives
  distinct branches after $l$ further inductions. Restriction to the first
  summands preserves their opposite values. Each resulting branch has ordinary
  top coefficient $(l+1)!2^l$.

These calculations do not construct the packet, the induction or the
Aubert action on a classical group.
