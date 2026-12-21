# The product of normalized Weyl operators for p-adic classical groups

`Langlands.Endoscopy.GenericIntertwining.classicalProduct` proves
[`ClassicalProductStatement.{u, v, l, g, d}`](ClassicalProductStatement.md).
It follows the argument of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §A.6, proof of Proposition 1.7.2 using Lemma A.6.1.
The identity holds at one parameter, with the two same-Levi identities in
the statement as hypotheses.

## The left translations

Write $Q$, $S$ and $T$ for `r.pullback`, `t.pullback` and `s.pullback`.
The proof takes `B` to be `J.factors R e ε hε μ Φ` and applies
[`padicClassical`](PadicClassicalProof.md) with the given Tits correction
`q` and central character comparison `hπ`. The three transports are

| Lean term | Lift | From | To | Scalar |
| --- | --- | --- | --- | --- |
| `q.p.transports_pullback` | `r` | $S$ | $T$ | `B.first` |
| `s.transports_pullback` | `s` | $T$ | $D''$ | `B.second` |
| `t.transports_pullback` | `t` | $S$ | $D''$ | `B.direct` |

Thus on the induction from $S$ the scaled left translations satisfy
$\ell_t=C\circ\ell_s\circ\ell_r$, where $C$ is `D''.map (q.p.cast π)`.
It identifies the targets induced from `s.act (r.act π)` and `t.act π`.

## The product

[`normalizedProductOn`](NormalizedProductOnProof.md) takes this cocycle
and the two given identities `hmult` and `hconj`. Writing $R$ and $R'$
for the families of $\pi$ and $r\pi$, its calculation is
$$
\begin{aligned}
\ell_t R_{S\mid D}
 &= C\,\ell_s\ell_r R_{S\mid Q} R_{Q\mid D} \\
 &= C\,\ell_s R'_{T\mid D'}\ell_r R_{Q\mid D}.
\end{aligned}
$$
The first equality factors the same-Levi map through $Q$ and uses the
cocycle. The second uses conjugation by $\tilde r$ and linearity to carry
`B.first` through $R'_{T\mid D'}$. Here the rightmost $\ell_r$ uses
`r.transports_pullback` from $Q$ to $D'$. The two resulting pairs of
maps are precisely the normalized operators of `s` on `r.act π` and of
`r` on `π`, in that order of composition.
