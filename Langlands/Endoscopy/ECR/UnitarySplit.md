# Exact multiplicities of the highest untwisted derivative

The last sentence of Remark C.4.6 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
p. 177, asserts that for a self-conjugate-dual unitary cuspidal block the
divided highest derivative of a tempered member has multiplicity $2^k$. The
module `Langlands.Endoscopy.ECR.UnitaryLine` proves in its theorem
`UnitaryLine.highest` only the bounds $1\le m\le c^k$. This module determines
$m$ exactly from the shape of the first unitary induction out of the residual
member. Under the hypotheses of `UnitaryLine` it proves:

* if every first induction is irreducible, then $m=c^k$;
* if $c=2$ and every first induction is a sum of two summands, each of whose
  derivatives contains the inducing class, then $m=2^{k-1}$ for $k\ge 1$;
* if $c=1$, then $m=1$.

So for a self-conjugate-dual block the value $2^k$ of the remark holds when
the first induction is irreducible, while $2^{k-1}$ holds on each tempered
summand when it splits. The value $2^k$ is then the multiplicity for the sum
of the summands, as `UnitaryDerivative.whole` computes for the entire induced
class.

## Hypotheses

As in `UnitaryLine`, the class of a tempered member $\sigma$ is the basis vector
$[\sigma]$ indexed by $j(\sigma)$, $F$ is the untwisted Jacquet projection and
$A$ the unitary induction, with $FA=AF+c$.

* `SplitStart S j F A φ`: for every member $r$ with parameter $\phi$ there are
  $p,q$ with $A[r]=[p]+[q]$, $[r]\le F[p]$ and $[r]\le F[q]$. The two lower
  bounds are what Frobenius reciprocity gives for two subrepresentations.
* `IrreducibleStart S j A φ`: for every member $r$ with parameter $\phi$ the
  class $A[r]$ is a single basis vector.

Both quantify over all members with parameter $\phi$, because the branch
calculation chooses the residual member.

## Proofs

`branch_of_first` repeats the induction of `UnitaryLine.branch`, but takes as
hypothesis an exact value $F[\tau]=m[t]$ for every first induction from a
member $t$ with parameter $\phi$ and every $\tau$ with $[\tau]\le A[t]$ and
$[t]\le F[\tau]$. It concludes

$$F^{k+1}[\sigma]=(k+1)!\,c^k m\,[r].$$

The base case is the hypothesis applied to the member produced by
`UnitaryLine.step`. The inductive step uses the `repeated` field and
`UnitaryDerivative.iterate` with one further induction, exactly as in
`UnitaryLine.branch`.

`first_of_split` supplies $m=1$: `UnitaryDerivative.split` gives
$F[p]=F[q]=[r]$, and $[\tau]\le[p]+[q]$ forces $\tau$ to be $p$ or $q$.
`first_of_irreducible` supplies $m=c$: if $A[t]=[p]$, the commutation relation
and $F[t]=0$ give $F[p]=c[t]$, and $[\tau]\le[p]$ forces $\tau=p$.

`highest_split` and `highest_irreducible` restate the result at order $k$,
with vanishing at order $k+1$ obtained by applying $F$ to the residual class,
as in `UnitaryLine.highest`. `highest_one` reads $m=1$ off the bound
$m\le 1^k$ of `UnitaryLine.highest`.

For a block $b$ and the pair consisting of two copies of $(b,1)$,
`selfDual_param` writes a parameter $P$ as
$\bigl(P-2k(b,1)\bigr)+k\cdot 2(b,1)$ with
$k=\lfloor\operatorname{mult}_P(b,1)/2\rfloor$, and shows that the remainder
does not contain the pair; this is the arithmetic of `UnitaryLine.selfDual`.
`selfDual_split` and `selfDual_irreducible` then specialize the two cases.

This module proves conditional calculations. It does not verify for any group
that a first induction splits or is irreducible, nor the Jacquet module and
reciprocity hypotheses of `UnitaryLine`.
