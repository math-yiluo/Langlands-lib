# Assembly of the transfer index of SL₂

Let $F$ be a number field, $G=\mathrm{SL}_2$ over $F$, `I` a trace index,
$e$ a bijection of elliptic traces with strongly regular elliptic classes
of $G$ compatible with `I.cl`, $M$ a dual model of $G$ and $R$ a section
of the general elliptic triples (`GaloisTransfer.TripleSection` in
[`RegularCoefficient`](../RegularCoefficient.md): one representative of
each equivalence class of `GaloisEllipticTriple`s). The theorem
`nonempty_transferIndex_of` builds the structure `TransferIndex I e M R` of
[`GaloisTransfer.SL2.Transfer`](Transfer.md), the first conjunct of
`GaloisTransfer.SL2.TransferStatement`, from two inputs:

* the neutral transfer `neutralTransfer` of
  [`NeutralTransfer`](NeutralTransfer.md), applied to the representative of
  the principal triple, and
* a hypothesis `hTor`: for each quadratic extension $E$ there is a
  general elliptic triple $A$ such that every triple equivalent to $A$
  carries a torus transfer for $E$.

The statements `SL2.StrongIndexStatement`,
`GaloisTransfer.RegularTransferStatement` and
`GaloisTransfer.EndoscopicPairCorrespondenceStatement` are further
hypotheses. This file proves neither them nor `hTor`.

## Disjointness

* `neutral_torus_false`: no triple carries both a neutral transfer and a
  torus transfer. A regular point $z$ of the norm-one torus exists
  (`TransferCoefficient.nonempty_regularPoints`). Its torus class is the
  neutral class of some trace $t$, so it comes from $(e(t),1)$ by the
  neutral transfer, while the torus transfer only allows pairs whose
  Kottwitz element is nontrivial.
* `torus_torus_eq`: a triple carries torus transfers for at most one
  quadratic extension. If torus transfers for $E$ and $E'$ live on the same
  triple, take a regular point $z$ for $E$ and the point $z'$ for $E'$ with
  the same class. With a nontrivial Kottwitz element $\kappa$
  (`exists_kottwitz_ne_one`), that class comes from
  $(e(\mathrm{tr}(E,z)),\kappa)$, so the second transfer gives
  $\mathrm{tr}(E',z')=\mathrm{tr}(E,z)$. The fibre clause of the trace
  index says the points above a trace are $(E,z)$ and $(E,z^{-1})$, so
  $E'=E$.

## The index

The proof of `nonempty_transferIndex_of` runs as follows.

1. The principal triple is equivalent to a unique representative $i_0$ of
   $R$, through an isomorphism $\varphi$ and a dual element $x$; the
   neutral transfer $N$ lives on $i_0$.
2. For each $E$, the representative $i_E$ of the triple $A$ given by
   `hTor` carries a torus transfer for $E$.
3. The index sends `none` to $i_0$ and `some E` to $i_E$. It is injective
   by `neutral_torus_false` and `torus_torus_eq`.
4. Activity, forward direction: let $w$ be an endoscopic class of a
   representative $i$. `RegularTransferStatement` gives a pair
   $(s,\kappa)$ from which $w$ comes. If $\kappa=1$, the principal class
   of $s$ also comes from $(s,1)$ (`comesFrom_principal`), so the first
   clause of `EndoscopicPairCorrespondenceStatement` makes $i$ equivalent
   to the principal triple, and uniqueness in $R$ gives $i=i_0$. If
   $\kappa\ne1$, write $e^{-1}(s)$ as the trace of a point $(E,z)$
   (`exists_tr`); the class of $z$ on $i_E$ comes from $(s,\kappa)$, so
   the same clause makes $i$ equivalent to $i_E$
   (`GaloisEllipticTriple.equivalent_refl` on the other side), and $i=i_E$.
5. Activity, backward direction: $i_0$ has the class of any elliptic trace
   (`TransferCoefficient.nonempty_ellipticTrace`) and $i_E$ the class of
   any regular point of the norm-one torus of $E$.
