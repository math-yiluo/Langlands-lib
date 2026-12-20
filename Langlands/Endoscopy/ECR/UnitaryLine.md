# Removing unitary pairs from tempered parameters

This is a conditional calculation for Remark C.4.6 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
pp. 176–177. The commutator comes from the shape of the structure formula
in Theorem C.1.1. The packet restriction input expresses the induction law
recalled in the remark.

`UnitaryLine` uses the parameter and generator values of a `DerivativeSystem`.
The class of a tempered member $\sigma$ in the ambient positive cone is the basis
vector $[\sigma]$ indexed by $j(\sigma)$. The untwisted Jacquet projection $F$
and induction $A$ satisfy $FA=AF+c$ for $c>0$. A pair $P$ is intended to consist of
a unitary cuspidal block and its conjugate dual. The calculation assumes

* $F[\sigma]=0$ when the parameter does not contain $P$,
* otherwise there is a tempered $t$ with $[\sigma]\le A[t]$ and $[t]\le F[\sigma]$,
  and the constituents of $A[t]$ satisfy `PairRestriction` for $P$,
* if the parameter of $t$ already contains $P$, then any such occurrence
  $[\sigma]\le A[t]$ exhausts the induced class.

These hypotheses require representation-theoretic verification in an application.
`step` cancels $P$ in the parameter equality for the constituent and restricts its
character to the old generators. Suppose $\phi_\sigma=\phi+kP$ with $P\not\le\phi$.
Iterating the restriction gives a member $r$ with parameter $\phi$ and the same
values as $\sigma$ on its generators. For $k>0$, `branch` gives

$$[\sigma]\le A^k[r],\qquad F^k[\sigma]=k!c^{k-1}e[r],\qquad 1\le e\le c.$$

At the first induction out of $r$, `UnitaryDerivative.constituent` bounds $e$ by
positivity and the occurrence of $[r]$ in the derivative. The repeated induction
hypothesis identifies the whole induced class at each subsequent step, so
`UnitaryDerivative.iterate` gives the next power. The induction preserves the
inequality by additivity of $A$.

`highest` includes $k=0$, gives the divided coefficient $m$ with $1\le m\le c^k$,
and proves vanishing at order $k+1$ by applying $F$ to the residual class. Hence
$m=1$ if $c=1$. For $P$ two copies of $(b,1)$ and $c=2$, `selfDual` takes
$k=\lfloor\operatorname{mult}(b,1)/2\rfloor$ and subtracts $2k$ copies.
The last sentence of Remark C.4.6 gives $2^k$. For a positive order, the branch
calculation allows $2^{k-1}$ as well. The latter occurs under the two-summand
hypotheses of `UnitaryDerivative.after_split`. No assertion of splitting for a
particular group is needed here.
