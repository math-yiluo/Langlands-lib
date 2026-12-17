# Comparing the intertwining and packet sums under ECR2

`Langlands.Endoscopy.Classification.localIntertwining` proves
[`LocalIntertwiningStatement`](LocalIntertwiningStatement.md). It isolates the
distribution calculation in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.6 p. 22 and §1.10 pp. 30–33, especially the start of
the proof of Lemma 1.10.2 on p. 31. The source is `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Fix the operator data `R` over transfers `D` and assume `D.ECR2 x`. For any
presentation $p$ and word $u$ put $y=s_u$ and $s=y+s_\psi$ in the additive
component coordinates. Write $d$ for the complex cast of `ECR.Kind.index` at
the target. This is $2$ for the full even orthogonal family, including its
formal degree-zero row, and $1$ in the other three families. In particular
$d\ne 0$, so multiplication by $d$ cancels the common normalization $d^{-1}$
and reflects equality.

## The two sums on full tests

For a residual occurrence $k$, let $c_k$ be its class, $A_k$ the integrated
induced action of $f$ for the specified Haar measure, and $T_k$ the map
`R.selfMap` for $u$ and $c_k$. This map applies the extension once after the
normalized intertwiner, as on p. 30. `BaseChange.twistedDistribution_apply`
gives the trace of $A_k\circ T_k$. Admissibility gives $A_k$ finite rank, so
`FiniteRankEnd.trace_comp_of_hasNoetherianRange` in reverse gives the trace
of $T_k\circ A_k$, the order on p. 31. No finite-rank condition on $T_k$ is
needed. Applying this equality term by term gives `htrace`,

$$d\,R.\mathrm{value}(p,u,f)
  = \sum_{k\in\mathrm{Occ}(p.\mathrm{residual})}\operatorname{tr}(T_k\circ A_k)
  = R.\mathrm{traceSum}(p,u,f).$$

Write $P(s,f)$ for `B.S.distribution` at the target packet. It evaluates the
pairing at the class of $s+s_\psi=y$, since $s_\psi+s_\psi=0$.
`Spectrum.distribution_shift` therefore gives `hpacket`,

$$d\,P(s,f)=\sum_{j\in\mathrm{Occ}(x)}
  \langle y,\pi_j\rangle_\psi\,\Theta_{\pi_j}(f)=C(f).$$

Here `B.sign` is precisely the pairing at the quotient image of $y$. Both
sums keep separate occurrences, even when several give the same class.

## Support and the full relation

The Arthur element has determinant zero in these coordinates, so
`Spectrum.support_shift` carries support at $y$ to support at $s$. For the
even orthogonal family this preserves the choice of the identity component
or the other coset. For every ordered pair $h$ matching $f$ under the
specified embedding at $s$, ECR2 now identifies its endoscopic product
$E_s(h)$ with $P(s,f)$. Multiplication by $d$ gives $d E_s(h)=C(f)$.

For **every** full test, `hcompare` combines the two sum formulas and cancels
$d$. Thus $P(s,f)=R.\mathrm{value}(p,u,f)$ is equivalent to
$C(f)=R.\mathrm{traceSum}(p,u,f)$. The forward implication for `R.ALIR x`
uses its full packet equality and retains `R.Compatible x`. Conversely,
retain compatibility and recover the full packet equality from the sum
identity. On supported matches at $s$, compose ECR2 with that equality to
obtain the remaining clause of `R.ALIR x`. This argument requires no
existence or spanning result for matching tensors. The further comparison
with scalar actions on individual summands in Lemma 1.10.2 is outside this
theorem.
