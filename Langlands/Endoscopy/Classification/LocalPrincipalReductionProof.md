# From principal Jacquet and induction comparisons to Aubert transfer

`LocalSystem.principalReduction` proves
[`PrincipalReductionStatement`](LocalPrincipalReduction.md) for the GL
comparison `Y` attached to the swap of `U.source x h c` at a co-tempered
key `x`. The three hypotheses `Normalized`, `Jacquet` and `Induction`
refer to the same [principal parabolic data](LocalPrincipalData.md) `A`.

## The signed sum

Fix a finite virtual character $v$ whose realization agrees with
`Y.transport.inputTrace` on **all** matching pairs. Now take any such
pair $(f,t)$. Write $t^\circ$ for the restriction of `t.val` to the
connected subgroup. For each ordinary label $q$ put

$$
F(q)=(A.\mathrm{ordinary}\ q).\mathrm{termSum}(v,t^\circ).
$$

The definition of `Y.cuts` gives the sum of `Y.cutTerm s f` over
reflection-stable cut sets $s$ with sign $(-1)^{\mathrm{rank}(s)}$.
For each such $s$, `Jacquet` applied to the input identity gives the
comparison on matching Levi tests required by `Induction`. Applying
`Induction` at $(f,t)$ replaces the unsigned term by

$$
\sum_{b\in\mathrm{weyl}(G,s)} F(\mathrm{project}(G,s,b)),
\qquad G=x.G.
$$

The sum counts each Weyl label even when two labels have the same
projection. The second clause of [`PrincipalCuts.signs`](LocalPrincipalSignsProof.md)
applied to $F$ collects these contributions and gives

$$
Y.\mathrm{cuts}(f)=\sum_{q\in\mathrm{standard}(G)}
  (-1)^{\mathrm{splitRank}(G,q)} F(q).
$$

## Extension to virtual characters

Write $I_q(\pi,t^\circ)$ for the ordinary induced Jacquet character
`(A.ordinary q).term π` evaluated at $t^\circ$, and write $\epsilon_q$
for the sign above. Let $D_\pi(t)$ be the value of
`U.J.virtual ((L.table K).P x) 0 π t.val` at the neutral component.
Both `Ordinary.termSum` and `Duality.realize` are
finite linear combinations. Expanding them reduces the conclusion to

$$
\sum_{q\in\mathrm{standard}(G)}\epsilon_q
   \sum_{\pi\in\mathrm{supp}(v)}v(\pi) I_q(\pi,t^\circ)
 = \sum_{\pi\in\mathrm{supp}(v)}v(\pi) D_\pi(t).
$$

`Finset.sum_comm` interchanges the two sums on the left. For each $\pi$,
`Normalized` expands $D_\pi(t)$ on the right as $\sum_q \epsilon_q I_q(\pi,t^\circ)$ over the standard labels.
Distributing $v(\pi)$ and commuting it past $\epsilon_q$ proves the
equality. This is [`Transfers.PrincipalAubert`](LocalAubertTransfer.md)
for the input trace and the signed cut trace.

The argument follows B. Xu, *On Mœglin’s parametrization of Arthur packets
for p-adic quasisplit Sp(N) and SO(N)*, Appendix A, pp. 946–948. It uses
the Jacquet comparison (A.2), compatibility with induction and the
weighted form of Proposition A.1 (A.3) to obtain (A.1) in these coordinates.
The geometric realization of the hypotheses is separate. The resulting
compatibility is the input to `AubertFamily.principal_of_aubert`
corresponding to the use of (A.1) for ECR1 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, proof of Theorem 5.4.1, p. 102.
