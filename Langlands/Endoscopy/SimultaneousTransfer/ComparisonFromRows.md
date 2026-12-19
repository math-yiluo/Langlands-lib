# Agreement of transfer at a shared Levi

`Langlands.Endoscopy.SimultaneousTransfer.comparisonFromRows` proves
[`ComparisonFromRowsStatement`](Comparison.md). In the comparison step of
Mœglin–Waldspurger I.4.11(i), several elliptic data can restrict to the
same proper pair. The key point is that the label of the pair determines
a single composite of linear maps. The [regular row criterion](RowRestrictionProof.md)
identifies every restriction with that composite, even after applying
an allowed automorphism.

## Constructing the extended map

Fix a covered [diagram](../SimultaneousTransfer.md) $D$ with layers $L$,
ambient matching rows $m$ satisfying `L.RowComparison m`, and a transfer
$T$ realizing $m$. Write $T_e$ for its projection to elliptic index $e$.
For each extended index $i$ define a linear map $F_i$ on the source quotient.

* If the label is `none`, `L.top_iff` supplies an $e$ with
  $\operatorname{top}(e)=i$. Injectivity of `D.top` makes $e$ unique.
  Set $F_i=T_e$, identifying the targets by this equality.
* If the label is `some p`, let $c_p$ be the source constant term and
  $S_{p,i}$ the given transfer `L.transfer` at this label. Set
  $F_i=S_{p,i}\circ c_p$. Any second description of the label gives the
  same $p$ by injectivity of `some`.

`LinearMap.pi` combines these coordinates into $U$, with $(Ux)_i=F_i(x)$.
Thus forgetting the Levi coordinates recovers $T$, and the proper
coordinates have the prescribed values. These are the `top` and `levi`
clauses of [`Layers.Comparison`](Filtration.md).

## Identifying all restrictions

Fix a relevant occurrence $r$ at $e$ and put $i=\operatorname{pair}(e,r)$.
By `L.proper` the label is `some p` for some $p$. The `relevant` row
hypothesis at $i$ gives one matching family $n$ realized by $S_{p,i}$.
For every $a\in D.\mathrm{aut}(i)$, it compares $m_e$ with $n$ along
$c_p$ and $a\circ R_{e,r}$, where $R_{e,r}$ is the stable restriction.
The first clause of `rowRestriction` applied to $T_e$ and $S_{p,i}$ gives

$$
 a\circ R_{e,r}\circ T_e = S_{p,i}\circ c_p = F_i.
$$

Evaluating at $x$ proves the additional equality in the statement. For
an explicitly supplied equality $\operatorname{pair}(e,r)=i$, Lean first
substitutes the pair index for $i$, so the target transport is the identity.
Taking $a=1$ gives the `relevant` clause. In particular, all occurrences
at this index have the same restricted value.

Coverage now gives two cases for invariance. At a top index, the `top`
row hypothesis compares $m_e$ with itself along the source identity and
$a$. The first clause of `rowRestriction` gives $a\circ T_e=T_e$. At an
index reached by a relevant occurrence the preceding two equations give

$$
 a((Ux)_i)=a(R_{e,r}(T_e x))=(Ux)_i.
$$

This proves membership in `D.fixed i` everywhere. Finally, for each
irrelevant occurrence the `irrelevant` row hypothesis supplies
`Matching.EmptyRestriction`. The second clause of `rowRestriction` makes
the auxiliary restriction composed with $T_e$ zero. This proves the last
comparison equation without requiring a transfer on the auxiliary space.
The geometric row identities and the existence of the input transfers
remain hypotheses throughout.
